#include <fcntl.h>
#include "base.h"
#include "store.h"
#include <atomic>
#include <mutex>
#include <pthread.h>
#include <sys/mman.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>
#include <vector>

thread_local Escape* g_escape = nullptr;
thread_local char g_decline_msg[160];

void leave(Escape* way, const char* why) noexcept {
  if (!way) decline("%s", why);   // nobody waits for it
  way->why = why;
  _longjmp(way->at, 1);
}

void decline(const char* fmt, ...) noexcept {
  va_list ap;
  va_start(ap, fmt);
  if (g_escape) {
    vsnprintf(g_decline_msg, sizeof g_decline_msg, fmt, ap);
    va_end(ap);
    leave(g_escape, "declined");
  }
  fputs("declined: ", stderr);
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
  va_end(ap);
  fflush(stderr);
  _exit(EXIT_DECLINE);
}

[[noreturn]] void bug(const char* file, int line, const char* what) {
  fprintf(stderr, "internal error: %s:%d: %s\n", file, line, what);
  fflush(stderr);
  abort();
}

thread_local char* g_stack_limit = nullptr;

void stack_exhausted() { decline("recursion too deep"); }

void set_stack_limit(size_t stack_size) {
  char* here = (char*)__builtin_frame_address(0);
  size_t reserve = 256 * 1024;
  if (stack_size <= 2 * reserve) { g_stack_limit = nullptr; return; }
  g_stack_limit = here - (stack_size - reserve);
}

// malloc has small pages for a block of 256 KB, and new ones for each. In a large
// file two page faults of three were for these, and when the process ends, one
// thread gives all pages back, one by one. So there blocks up to 16 MB come from
// one place with large pages. A block that is freed is kept for the next of its
// size, and from each power of two to the next there are only four sizes.
namespace {
struct Pool {
  static const size_t LEAST = (size_t)1 << 18, MOST = (size_t)1 << 24, UNIT = LEAST / 4, ROOM = (size_t)1 << 34;
  static const u32 SIZES = 25;
  struct Block { Block* next; };
  char* room = nullptr;   // from before there are other threads; null for a small file
  std::mutex mutex;       // for what follows
  size_t used = 0;
  Block* kept[SIZES] = {};
  u8 size_of[ROOM / UNIT] = {};   // of the block that begins there

  static size_t bytes_of(u32 size) { return UNIT * (4 + size % 4) << size / 4; }
  bool is_for(size_t n) const { return room && n >= LEAST && n <= MOST; }
  bool has(const void* p) const { return room && (uintptr_t)p - (uintptr_t)room < ROOM; }
  // Nobody is to count on what a new block holds, or look at one that is freed.
  static void spoil(void* p, u32 size) {
#ifdef PLU_DEBUG
    memset(p, 0xEB, bytes_of(size));
#else
    (void)p;
    (void)size;
#endif
  }
  // Null if all room is used.
  void* take(size_t n) {
    u32 size = 0;
    while (bytes_of(size) < n) size++;
    std::lock_guard<std::mutex> lock(mutex);
    if (Block* const b = kept[size]) {
      kept[size] = b->next;
      spoil(b, size);
      return b;
    }
    const size_t at = used, bytes = bytes_of(size);
    if (bytes > ROOM - at) return nullptr;
    used += bytes;
    size_of[at / UNIT] = (u8)size;
    spoil(room + at, size);
    return room + at;
  }
  void give(void* p) {
    const size_t at = (size_t)((char*)p - room);
    std::lock_guard<std::mutex> lock(mutex);
    DCHECK(at % UNIT == 0 && at < used);
    const u32 size = size_of[at / UNIT];
    spoil(p, size);
    Block* const b = (Block*)p;
    b->next = kept[size];
    kept[size] = b;
  }
};
Pool g_pool;
bool g_large_file = false;
}  // namespace

void expect_large_file() {
  g_large_file = true;
#ifndef PLU_ASAN   // it knows where a block of malloc ends
  if (!g_pool.room) g_pool.room = (char*)reserve_pages(Pool::ROOM);
#endif
}

Range pool_range() { return Range{g_pool.room, g_pool.used}; }

void* xmalloc(size_t n) {
  void* p = g_pool.is_for(n) ? g_pool.take(n) : nullptr;
  if (!p) p = malloc(n ? n : 1);
  if (!p) decline("out of memory");
  return p;
}

void xfree(void* p) {
  if (g_pool.has(p)) g_pool.give(p);
  else free(p);
}

void* xrealloc(void* p, size_t had, size_t n) {
  if (!g_pool.has(p) && !g_pool.is_for(n)) {
    void* const q = realloc(p, n ? n : 1);
    if (!q) decline("out of memory");
    return q;
  }
  void* const q = xmalloc(n);
  if (p) memcpy(q, p, had < n ? had : n);
  xfree(p);
  return q;
}

// How many large pages Linux has ready; -1 if it does not say.
long large_pages_ready() {
#ifdef __linux__
  const int fd = open("/proc/buddyinfo", O_RDONLY | O_CLOEXEC);
  if (fd < 0) return -1;
  char text[8192];
  const ssize_t n = read(fd, text, sizeof text - 1);
  close(fd);
  if (n <= 0) return -1;
  text[n] = 0;
  // Node 0, zone   Normal   12   7   0 ...: free blocks of 1, 2, 4, ... pages
  const int LARGE = 9;
  long sum = 0;
  for (const char* p = text; (p = strstr(p, "zone")) != nullptr;) {
    p += 4;
    while (*p == ' ') p++;
    while (*p > ' ') p++;
    for (int order = 0;; order++) {
      while (*p == ' ') p++;
      if (*p < '0' || *p > '9') break;
      long k = 0;
      while (*p >= '0' && *p <= '9') k = k * 10 + (*p++ - '0');
      if (order >= LARGE) sum += k << (order - LARGE);
    }
  }
  return sum;
#else
  return -1;
#endif
}

// The number after this word at the start of a line.
static u64 number_after(const char* text, const char* key) {
  const size_t n = strlen(key);
  for (const char* p = text; p; p = strchr(p, '\n')) {
    if (*p == '\n') p++;
    if (strncmp(p, key, n) != 0) continue;
    for (p += n; *p == ' ' || *p == ':'; p++) {}
    return strtoull(p, nullptr, 10);
  }
  return 0;
}
bool small_file(const char* path, char* text, size_t room) {
  const int fd = open(path, O_RDONLY | O_CLOEXEC);
  if (fd < 0) return false;
  size_t n = 0;
  for (ssize_t r; n + 1 < room && (r = read(fd, text + n, room - 1 - n)) > 0;) n += (size_t)r;
  close(fd);
  text[n] = 0;
  return n != 0;
}
// What Linux says for the whole machine.
static bool counts_of_machine(MemoryCounts& c) {
  char text[1 << 14];
  if (!small_file("/proc/vmstat", text, sizeof text)) return false;
  c.given = number_after(text, "thp_fault_alloc ");
  c.refused = number_after(text, "thp_fault_fallback ");
  c.searches = number_after(text, "compact_stall ");
  c.reclaims = number_after(text, "allocstall_normal ") + number_after(text, "allocstall_movable ");
  return true;
}
MemoryCounts memory_counts() {
  MemoryCounts c;
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
  c.user = (double)u.ru_utime.tv_sec + (double)u.ru_utime.tv_usec * 1e-6;
  c.system = (double)u.ru_stime.tv_sec + (double)u.ru_stime.tv_usec * 1e-6;
  counts_of_machine(c);
  return c;
}
u64 memory_free() {
  char text[4096];
  return small_file("/proc/meminfo", text, sizeof text) ? number_after(text, "MemFree") << 10 : 0;
}

// All large arrays are filled from one end and read all over.
static const size_t LARGE_ENOUGH = (size_t)4 << 20;
void want_large_pages(void* p, size_t bytes) {
#ifdef MADV_HUGEPAGE
  static const bool off = getenv("PLU_SMALL_PAGES") != nullptr;
  if (bytes >= LARGE_ENOUGH && !off) madvise(p, bytes, MADV_HUGEPAGE);
#else
  (void)p;
  (void)bytes;
#endif
}

u32 g_large_pages_off = 0;
#ifdef __linux__
#ifndef PR_SET_THP_DISABLE
#define PR_SET_THP_DISABLE 41   // since Linux 3.15
#endif
#endif
void mind_large_pages(bool given_back) {
#ifdef __linux__
  static std::atomic_flag busy = ATOMIC_FLAG_INIT;
  static bool off = false, looked = false;
  static MemoryCounts last;   // when it looked before
  static long left = 0;       // so many were ready when it stopped: Linux keeps some to itself
  if (!g_large_file || busy.test_and_set(std::memory_order_acquire)) return;
  MemoryCounts c;
  const bool known = counts_of_machine(c);
  const long ready = large_pages_ready();
  // It tries in vain, and more often than it gives one.
  const bool in_vain = known && looked && c.searches - last.searches >= 4 && c.refused - last.refused >= c.given - last.given;
  bool turn = off ? given_back || ready >= left + 64 : in_vain && !given_back;
  last = c;
  looked = known;
#ifdef PLU_DEBUG
  turn = true;   // so that both happen
#endif
  if (turn && prctl(PR_SET_THP_DISABLE, (unsigned long)!off, 0ul, 0ul, 0ul) == 0) {
    off = !off;
    left = ready;
    g_large_pages_off += off;
  }
  busy.clear(std::memory_order_release);
#else
  (void)given_back;
#endif
}

static size_t page_size() {
  static const size_t n = (size_t)sysconf(_SC_PAGESIZE);
  return n;
}
static size_t whole_pages(size_t bytes) { return (bytes + page_size() - 1) & ~(page_size() - 1); }

// With one more page behind. Nobody has any business there, and the checking
// build makes sure: it puts the array's end at that page and locks it.
void* reserve_pages(size_t bytes, bool large) {
  const size_t len = whole_pages(bytes ? bytes : 1);
  int flags = MAP_PRIVATE | MAP_ANON;
#ifdef MAP_NORESERVE
  flags |= MAP_NORESERVE;
#endif
  // In a large file from where a large page begins: what comes before the first
  // of these would be on small ones.
  const size_t edge = g_large_file && len >= LARGE_ENOUGH ? (size_t)2 << 20 : page_size();
  char* p = (char*)mmap(nullptr, len + edge, PROT_READ | PROT_WRITE, flags, -1, 0);
  if (p == MAP_FAILED) decline("cannot reserve %zu bytes", bytes);
  p = (char*)(((uintptr_t)p + edge - 1) & ~(uintptr_t)(edge - 1));
  if (large) want_large_pages(p, len);
#ifdef PLU_DEBUG
  CHECK(mprotect(p + len, page_size(), PROT_NONE) == 0);
  p += (len - bytes) & ~(size_t)63;
#endif
  return p;
}

void release_pages(void* p, size_t bytes) {
  if (p) munmap((void*)((uintptr_t)p & ~(uintptr_t)(page_size() - 1)), whole_pages(bytes ? bytes : 1) + page_size());
}

void renew_pages(void* p, size_t bytes) {
  // Only whole pages can go. What the range has of a page at either end is
  // cleared by hand: the caller relies on finding nothing but zeros.
  const uintptr_t page = page_size(), from = (uintptr_t)p, to = from + bytes;
  const uintptr_t lo = (from + page - 1) & ~(page - 1), hi = to & ~(page - 1);
  if (hi <= lo) {
    memset(p, 0, bytes);
    return;
  }
  memset(p, 0, lo - from);
  memset((void*)hi, 0, to - hi);
  int flags = MAP_PRIVATE | MAP_ANON | MAP_FIXED;
#ifdef MAP_NORESERVE
  flags |= MAP_NORESERVE;
#endif
  if (mmap((void*)lo, hi - lo, PROT_READ | PROT_WRITE, flags, -1, 0) == MAP_FAILED) decline("cannot renew pages");
  want_large_pages((void*)lo, hi - lo);
}

// On Linux a page that is read before it is written is at first one page of
// zeros that everybody shares. The first write then has to replace it, and to
// interrupt all processors that run a thread of ours to say so. With eight
// threads that took 20 times as long as a page that is written at once. So
// what several threads look at before anything is there has its pages made
// beforehand.
std::atomic<u64> g_made_bytes{0}, g_made_ns{0};
void populate_pages(void* p, size_t bytes) {
#ifdef __linux__
  struct Took {
    const double begun = now_seconds();
    ~Took() { g_made_ns.fetch_add((u64)((now_seconds() - begun) * 1e9), std::memory_order_relaxed); }
  } took;
  g_made_bytes.fetch_add(bytes, std::memory_order_relaxed);
  const uintptr_t page = page_size();
  const uintptr_t lo = (uintptr_t)p & ~(page - 1), hi = ((uintptr_t)p + bytes + page - 1) & ~(page - 1);
#ifndef MADV_POPULATE_WRITE
#define MADV_POPULATE_WRITE 23   // since Linux 5.14
#endif
  if (madvise((void*)lo, hi - lo, MADV_POPULATE_WRITE) == 0) return;
  for (uintptr_t q = lo; q < hi; q += page) __atomic_fetch_or((u8*)q, 0, __ATOMIC_RELAXED);
#else
  (void)p;
  (void)bytes;
#endif
}

size_t populate_new_pages(void* p, size_t bytes) {
#ifdef __linux__
#ifndef RUSAGE_THREAD
#define RUSAGE_THREAD 1
#endif
  // This thread has one page fault for each page, small or large.
  struct rusage u;
  getrusage(RUSAGE_THREAD, &u);
  const long before = u.ru_minflt;
  populate_pages(p, bytes);
  getrusage(RUSAGE_THREAD, &u);
  const size_t LARGE = (size_t)2 << 20, small = (size_t)(u.ru_minflt - before) * page_size();
  return small < bytes ? (bytes - small) / (LARGE - page_size()) * LARGE : 0;
#else
  populate_pages(p, bytes);
  return 0;
#endif
}

// When a process ends, one thread gives all its memory back. Small pages are so
// many that this takes a while.
static uintptr_t first_page(Range r) { return ((uintptr_t)r.p + page_size() - 1) & ~(uintptr_t)(page_size() - 1); }
static uintptr_t end_of_pages(Range r) { return ((uintptr_t)r.p + r.bytes) & ~(uintptr_t)(page_size() - 1); }
void give_back_pages(const Range* ranges, size_t n, int threads) {
#ifdef __linux__
  std::vector<Range> pieces;
  const uintptr_t STEP = (uintptr_t)32 << 20;
  for (size_t i = 0; i < n; i++) {
    const uintptr_t end = end_of_pages(ranges[i]);
    for (uintptr_t at = first_page(ranges[i]), to; at < end; at = to) {
      to = (at / STEP + 1) * STEP;   // where a large page would end, too
      if (to > end) to = end;
      pieces.push_back(Range{(void*)at, to - at});
    }
  }
  struct Job { std::atomic<size_t> next; size_t n; const Range* pieces; } job;
  job.next = 0;
  job.n = pieces.size();
  job.pieces = pieces.data();
  const auto work = [](void* arg) -> void* {
    Job& j = *(Job*)arg;
    for (size_t i; (i = j.next.fetch_add(1)) < j.n;) madvise(j.pieces[i].p, j.pieces[i].bytes, MADV_DONTNEED);
    return nullptr;
  };
  pthread_t others[64];
  size_t started = 0;
  while (started + 1 < (size_t)threads && started + 1 < job.n && started < 64 && pthread_create(&others[started], nullptr, work, &job) == 0) started++;
  work(&job);
  for (size_t i = 0; i < started; i++) pthread_join(others[i], nullptr);
#else
  (void)ranges;
  (void)n;
  (void)threads;
#endif
}
#ifdef PLU_DEBUG
void lock_pages(Range r) {
  const uintptr_t from = first_page(r), to = end_of_pages(r);
  if (from < to) CHECK(mprotect((void*)from, to - from, PROT_NONE) == 0);
}
#endif

double now_seconds() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

double lone_read(const void* from, u64 lines) {
  const u32 N = 1000;
  u64 x = 1;
  const double t0 = now_seconds();
  for (u32 i = 0; i < N; i++) x = x * 0x9E3779B97F4A7C15ull + load64((const char*)from + ((x >> 32) * lines >> 32) * 64) + i;
  const double t = now_seconds() - t0;
  return x ? t * 1e9 / N : 0;
}
double clock_rate() {
  const u32 N = 100000;
  u64 x = 1;
  const double t0 = now_seconds();
  for (u32 i = 0; i < N; i++) x = (x ^ x >> 7) * 0x9E3779B97F4A7C15ull;   // five cycles on x86
  const double t = now_seconds() - t0;
  return x ? 5e-9 * N / t : 0;
}

void* Arena::alloc_slow(size_t n) {
  // Park the current block and take a spare one that fits, or a new one.
  size_t need = n + sizeof(Blk);
  Blk* b = nullptr;
  Blk** link = &spare;
  while (*link) {
    if ((*link)->size >= need) { b = *link; *link = b->next; break; }
    link = &(*link)->next;
  }
  if (!b) {
    size_t sz = blk_size;
    if (sz < need) sz = need;
    b = (Blk*)xmalloc(sz);
    b->size = sz;
  }
  b->next = blks;
  blks = b;
  total += b->size;
  cur = (u8*)b + sizeof(Blk);
  lim = (u8*)b + b->size;
  void* r = cur;
  cur += n;
  return r;
}

void Arena::reset() {
  while (blks) {
    Blk* b = blks;
    blks = b->next;
    b->next = spare;
    spare = b;
  }
  cur = lim = nullptr;
  total = 0;
}

void Arena::free_all() {
  reset();
  while (spare) {
    Blk* b = spare;
    spare = b->next;
    xfree(b);
  }
}

void Arena::release_to(Mark m) {
  while (blks != m.blk) {
    Blk* b = blks;
    blks = b->next;
    total -= b->size;
    b->next = spare;
    spare = b;
  }
  if (blks) {
    cur = m.cur;
    lim = (u8*)blks + blks->size;
  } else {
    cur = lim = nullptr;
  }
}

// Long inputs go by 64 bytes, in four sums that do not wait for each other:
// numbers can have a million bits, and are hashed whenever one is made.
static FORCE_INLINE u64 mul_fold(u64 a, u64 b) {
  const u128 r = (u128)a * b;
  return (u64)r ^ (u64)(r >> 64);
}
u64 hash_bytes(const u8* p, size_t n, u64 seed) {
  u64 h = seed ^ (n * 0x9e3779b97f4a7c15ull);
  if (n >= 64) {
    u64 a = h, b = h, c = h, d = h;
    do {
      a = mul_fold(a ^ load64(p), load64(p + 8) ^ 0xa0761d6478bd642full);
      b = mul_fold(b ^ load64(p + 16), load64(p + 24) ^ 0xe7037ed1a0b428dbull);
      c = mul_fold(c ^ load64(p + 32), load64(p + 40) ^ 0x8ebc6af09c88c6e3ull);
      d = mul_fold(d ^ load64(p + 48), load64(p + 56) ^ 0x589965cc75374cc3ull);
      p += 64;
      n -= 64;
    } while (n >= 64);
    h = hash2(hash2(a, b), hash2(c, d));
  }
  while (n >= 8) {
    h = mix64(h ^ load64(p)) * 0x9fb21c651e98df25ull;
    p += 8;
    n -= 8;
  }
  if (n) {
    u64 t = 0;
    memcpy(&t, p, n);
    h = mix64(h ^ t) * 0x9fb21c651e98df25ull;
  }
  return mix64(h);
}

void Map64::init(u32 cap_pow2) {
  xfree(t);
  if (cap_pow2 < 16) cap_pow2 = 16;
  t = (Slot*)xmalloc((size_t)cap_pow2 * sizeof(Slot));
  memset((void*)t, 0, (size_t)cap_pow2 * sizeof(Slot));
  mask = cap_pow2 - 1;
  count = 0;
}

void Map64::clear() {
  if (t) memset((void*)t, 0, ((size_t)mask + 1) * sizeof(Slot));
  count = 0;
}

void Map64::grow() {
  if (!t) { init(64); return; }
  Slot* old = t;
  u32 oldcap = mask + 1;
  if (oldcap >= 0x40000000u) decline("hash table too large");
  t = nullptr;
  init(oldcap * 2);
  for (u32 i = 0; i < oldcap; i++) {
    if (old[i].k) {
      u32 j = (u32)mix64(old[i].k) & mask;
      while (t[j].k) j = (j + 1) & mask;
      t[j] = old[i];
      count++;
    }
  }
  xfree(old);
}

// Whether they are in use or not, no place has a later stamp than the current one,
// and none that is not in use has the current one.
template <class Slot> static void new_gen(Slot* t, u32 room, u32* gen) {
  if (++*gen) return;
  memset((void*)t, 0, ((size_t)room + 1) * sizeof(Slot));
  *gen = 1;
}
// Twice as many places, all empty. Returns what the old ones held, for the caller to
// free, and their stamp. They stay where they are if there is room behind them.
template <class Slot> static Slot* make_twice(Slot** t, u32* mask, u32* room, u32* gen, u32* old_gen) {
  const size_t had = (size_t)*mask + 1;
  *old_gen = *gen;
  Slot* old = *t;
  if (*room > *mask) {
    old = (Slot*)xmalloc(had * sizeof(Slot));
    memcpy((void*)old, (const void*)*t, had * sizeof(Slot));
    new_gen(*t, *room, gen);
  } else {
    if (had * 2 > 0xFFFFFFFFu) decline("table too large");
    *t = (Slot*)xmalloc(had * 2 * sizeof(Slot));
    memset((void*)*t, 0, had * 2 * sizeof(Slot));
    *room = (u32)(had * 2 - 1);
    *gen = 1;
  }
  *mask = (u32)(had * 2 - 1);
  return old;
}

void GenMap::clear() {
  if (!t) return;
  new_gen(t, room, &gen);
  mask = mask_when_empty(mask, count, 255);
  count = 0;
}

void GenMap::grow() {
  if (!t) {
    t = (Slot*)xmalloc(256 * sizeof(Slot));
    memset((void*)t, 0, 256 * sizeof(Slot));
    mask = room = 255;
    gen = 1;
    return;
  }
  const u32 old_cap = mask + 1;
  u32 g;
  Slot* const old = make_twice(&t, &mask, &room, &gen, &g);
  for (u32 i = 0; i < old_cap; i++) {
    if (old[i].gen != g) continue;
    u32 j = (u32)mix64(old[i].k) & mask;
    while (t[j].gen == gen) j = (j + 1) & mask;
    t[j] = old[i];
    t[j].gen = gen;
  }
  xfree(old);
}

void IdTable::init(u32 cap_pow2) {
  xfree(t);
  t = (Slot*)xmalloc((size_t)cap_pow2 * sizeof(Slot));
  memset((void*)t, 0, (size_t)cap_pow2 * sizeof(Slot));
  mask = room = cap_pow2 - 1;
  count = 0;
  gen = 1;
}

void IdTable::clear() {
  if (!t) { init(1024); return; }
  new_gen(t, room, &gen);
  mask = mask_when_empty(mask, count, 1023);
  count = 0;
}
IdTable::Slot* IdTable::twice(u32* old_gen) { return make_twice(&t, &mask, &room, &gen, old_gen); }
