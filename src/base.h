// pluplu: a Lean 4 kernel in C++ for FTLC.
// Common definitions: integer types, arenas, growable arrays, hashing.
#pragma once
#include <setjmp.h>
#include <cstdint>
#include <cstddef>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdarg>
#include <atomic>
#include <new>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int32_t i32;
typedef int64_t i64;
typedef unsigned __int128 u128;

#define LIKELY(x) __builtin_expect(!!(x), 1)
#define UNLIKELY(x) __builtin_expect(!!(x), 0)
#define NOINLINE __attribute__((noinline))
#define FORCE_INLINE inline __attribute__((always_inline))

static const u32 NONE = 0xFFFFFFFFu;

// Exit codes of the Lean Kernel Arena protocol.
enum { EXIT_ACCEPT = 0, EXIT_REJECT = 1, EXIT_DECLINE = 2 };

// A way out of work that cannot be finished, back to where it was tried. It is
// no exception, because FTLC asks after every call that may throw whether one
// is under way, and in the busiest parts of this program that is every call.
// No destructor runs on the way out: what is left behind has to be in order
// without, and may at most hold a little memory that nobody frees.
struct Escape {
  jmp_buf at;
  const char* volatile why;
};
[[noreturn]] NOINLINE void leave(Escape* way, const char* why) noexcept;
// Do f, which may be left by way of `way`: null if it came to its end, else
// why it was left. No exception may leave f.
template <class F> NOINLINE const char* attempt(Escape*& way, F&& f) noexcept {
  Escape here;
  Escape* const outer = way;
  way = &here;
  if (_setjmp(here.at) == 0) {
    f();
    way = outer;
    return nullptr;
  }
  way = outer;
  return here.why;
}

// A resource limit or an input this checker does not support: decline.
// Where g_escape leads somewhere only the work in progress is given up,
// because another declaration may still be rejected; else the process ends.
extern thread_local Escape* g_escape;
extern thread_local char g_decline_msg[160];
[[noreturn]] void decline(const char* fmt, ...) noexcept;
// Has the stack grown below this limit? Asked by the address of a local, for
// FTLC inlines nothing into a function that asks where its own frame is, and
// the functions that need this check are the busiest. Only the address
// sanitizer may keep a local somewhere else.
#if defined(__SANITIZE_ADDRESS__)
#define PLU_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define PLU_ASAN 1
#endif
#endif
#if defined(__SANITIZE_ADDRESS__) || defined(__SANITIZE_THREAD__)
#define PLU_SANITIZED 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer)
#define PLU_SANITIZED 1
#endif
#endif
FORCE_INLINE bool stack_below(const char* limit) {
#ifdef PLU_ASAN
  return (uintptr_t)__builtin_frame_address(0) < (uintptr_t)limit;
#else
  char here;
  return (uintptr_t)&here < (uintptr_t)limit;
#endif
}
// Guard against running off the thread's stack: decline instead.
extern thread_local char* g_stack_limit;
[[noreturn]] NOINLINE void stack_exhausted();
#define CHECK_STACK() \
  do { if (UNLIKELY(stack_below(g_stack_limit))) stack_exhausted(); } while (0)
// Call once in each thread that runs a kernel; size is the thread's stack size.
void set_stack_limit(size_t stack_size);

// An internal invariant failed: a bug. Aborts.
[[noreturn]] void bug(const char* file, int line, const char* what);
#define CHECK(c) do { if (UNLIKELY(!(c))) bug(__FILE__, __LINE__, #c); } while (0)
#ifdef PLU_DEBUG
#define DCHECK(c) CHECK(c)
static const bool IN_DEBUG = true;
#else
#define DCHECK(c) do { } while (0)
static const bool IN_DEBUG = false;
#endif

void* xmalloc(size_t n);
void* xrealloc(void* p, size_t had, size_t n);   // had: bytes in use so far
void xfree(void* p);
// To be said before there are other threads: this file is large. From here on what
// is asked for comes in large pages where it can. In a small file to clear one of
// these would take longer than what is done there.
void expect_large_file();
// Reserve zeroed address space; pages are committed on first touch. Large pages
// are asked for if there is reason to think that they will be filled.
long large_pages_ready();
void* reserve_pages(size_t bytes, bool large = true);
void want_large_pages(void* p, size_t bytes);
// If Linux has no large page ready it makes one, by moving other pages out of the
// way. That takes about as long as to hand out 512 small ones, but often it finds
// none, and tries again for the next. So the threads look now and then whether it
// has come to that. Then this program goes on without large pages, until there are
// more again. `given_back`: there should be now.
void mind_large_pages(bool given_back = false);
extern u32 g_large_pages_off;   // how many times it has come to that
// So many threads give back what nobody will look at again: the whole pages in
// each of the ranges.
struct Range { void* p = nullptr; size_t bytes = 0; };

// Steps that are taken in order, each as soon as it can be, by whichever thread
// is there, one thread at a time. Who finds another at it leaves, since that one
// looks again after it has given the flag back. The look has to come after the
// flag is free for all to see, and only the strong order says so: with a weaker
// one the processor may look while the flag is still on its way. Then both leave,
// and a step that nothing else follows is never taken.
struct InOrder {
  std::atomic_flag taken = ATOMIC_FLAG_INIT;
  // more: can the next step be taken? Whoever makes it possible says so in the
  // strong order, too, and then comes here. step: take it; false if it cannot go
  // on, now and for good.
  template <class More, class Step> FORCE_INLINE bool run(More&& more, Step&& step) {
    while (more()) {
      if (taken.test_and_set(std::memory_order_seq_cst)) return true;
      bool good = true;
      while (good && more()) good = step();
      taken.clear(std::memory_order_seq_cst);
      if (!good) return false;
    }
    return true;
  }
};
void give_back_pages(const Range* ranges, size_t n, int threads);
#ifdef PLU_DEBUG
void lock_pages(Range r);   // and see to it that nobody does
#endif
Range pool_range();   // where large blocks of xmalloc are
void release_pages(void* p, size_t bytes);
void renew_pages(void* p, size_t bytes);   // all zeros again, and the memory given back
extern std::atomic<u64> g_made_bytes, g_made_ns;   // what populate_pages did, all threads together
bool small_file(const char* path, char* text, size_t room);   // all of it, with a zero behind it
void populate_pages(void* p, size_t bytes);   // have the memory now; what is there stays
// The same for memory where nothing is yet. Returns how much of it came in large pages.
size_t populate_new_pages(void* p, size_t bytes);
double now_seconds();

// What a machine is like that one cannot log in to: nanoseconds until main
// memory answers, if each read has to wait for the last and goes to any of so
// many lines; and the clock rate in GHz. Each takes about a tenth of a
// millisecond.
double lone_read(const void* from, u64 lines);
double clock_rate();

// ---------------------------------------------------------------------------
// Bump arena. Memory is returned only by reset() or release_to().
struct Arena {
  struct Blk { Blk* next; size_t size; };
  u8* cur = nullptr;
  u8* lim = nullptr;
  Blk* blks = nullptr;      // most recent first
  Blk* spare = nullptr;     // blocks kept for reuse
  size_t blk_size;
  size_t total = 0;         // bytes handed out by blocks in use

  explicit Arena(size_t block = (size_t)1 << 20) : blk_size(block) {}
  Arena(const Arena&) = delete;
  Arena& operator=(const Arena&) = delete;

  FORCE_INLINE void* alloc(size_t n) {
    n = (n + 7) & ~(size_t)7;
    if (UNLIKELY((size_t)(lim - cur) < n)) return alloc_slow(n);
    void* r = cur;
    cur += n;
    return r;
  }
  template <class T> FORCE_INLINE T* make(size_t count = 1) { return (T*)alloc(sizeof(T) * count); }
  void* alloc_slow(size_t n);
  void reset();             // keep blocks for reuse
  void free_all();
  struct Mark { Blk* blk; u8* cur; };
  Mark mark() const { return Mark{blks, cur}; }
  void release_to(Mark m);
};

// ---------------------------------------------------------------------------
// Growable array of trivially copyable values.
template <class T> struct Vec {
  T* d = nullptr;
  u32 n = 0;
  u32 cap = 0;
  Vec() {}
  Vec(const Vec&) = delete;
  Vec& operator=(const Vec&) = delete;
  ~Vec() { xfree(d); }
  // By value: the argument may be an element of this very array.
  FORCE_INLINE void push(T v) {
    if (UNLIKELY(n == cap)) grow(n + 1);
    d[n++] = v;
  }
  FORCE_INLINE T& operator[](size_t i) { return d[i]; }
  FORCE_INLINE const T& operator[](size_t i) const { return d[i]; }
  FORCE_INLINE T& back() { return d[n - 1]; }
  FORCE_INLINE T pop() { return d[--n]; }
  void clear() { n = 0; }
  u32 size() const { return n; }
  bool empty() const { return n == 0; }
  void reserve(size_t want) { if (want > cap) grow(want); }
  void resize(size_t want) { reserve(want); n = (u32)want; }
  void resize_zero(size_t want) {
    reserve(want);
    if (want > n) memset((void*)(d + n), 0, (want - n) * sizeof(T));
    n = (u32)want;
  }
  T* begin() { return d; }
  T* end() { return d + n; }
  const T* begin() const { return d; }
  const T* end() const { return d + n; }
  NOINLINE void grow(size_t want) {
    size_t c = cap ? (size_t)cap * 2 : 8;
    if (c < want) c = want;
    if (c > 0xFFFFFFF0u) decline("array too large");
    d = (T*)xrealloc((void*)d, cap * sizeof(T), c * sizeof(T));
    cap = (u32)c;
  }
  void append(const T* src, size_t count) {
    reserve((size_t)n + count);
    if (count) memcpy((void*)(d + n), src, count * sizeof(T));
    n += (u32)count;
  }
  void release() { xfree(d); d = nullptr; n = cap = 0; }
};

// ---------------------------------------------------------------------------
// Hashing.
FORCE_INLINE u64 mix64(u64 x) {
  x ^= x >> 32;
  x *= 0xd6e8feb86659fd93ull;
  x ^= x >> 32;
  x *= 0xd6e8feb86659fd93ull;
  x ^= x >> 32;
  return x;
}
FORCE_INLINE u64 hash2(u64 a, u64 b) { return mix64(a * 0x9e3779b97f4a7c15ull + b + 0x7f4a7c159e3779b9ull); }
FORCE_INLINE u64 hash3(u64 a, u64 b, u64 c) { return hash2(hash2(a, b), c); }
FORCE_INLINE u64 load64(const void* p) { u64 v; memcpy(&v, p, 8); return v; }
FORCE_INLINE u32 load32(const void* p) { u32 v; memcpy(&v, p, 4); return v; }
u64 hash_bytes(const u8* p, size_t n, u64 seed);

// Open-addressing map from a nonzero u64 key to a u32 value.
struct Map64 {
  struct Slot { u64 k; u32 v; u32 pad; };
  Slot* t = nullptr;
  u32 mask = 0;
  u32 count = 0;
  Map64() {}
  Map64(const Map64&) = delete;
  Map64& operator=(const Map64&) = delete;
  ~Map64() { xfree(t); }
  void init(u32 cap_pow2);
  void clear();
  void grow();
  // Returns the slot for key k; *found says whether it was present. A missing
  // key gets a new slot whose value the caller must set.
  FORCE_INLINE u32* slot(u64 k, bool* found) {
    if (UNLIKELY((u64)(count + 1) * 4 > (u64)mask * 3)) grow();
    u32 i = (u32)mix64(k) & mask;
    for (;;) {
      Slot& s = t[i];
      if (s.k == k) { *found = true; return &s.v; }
      if (s.k == 0) { s.k = k; count++; *found = false; return &s.v; }
      i = (i + 1) & mask;
    }
  }
  FORCE_INLINE u32 get(u64 k, u32 dflt = NONE) const {
    if (!t) return dflt;
    u32 i = (u32)mix64(k) & mask;
    for (;;) {
      const Slot& s = t[i];
      if (s.k == k) return s.v;
      if (s.k == 0) return dflt;
      i = (i + 1) & mask;
    }
  }
  void put(u64 k, u32 v) { bool f; *slot(k, &f) = v; }
};

// Length-prefixed bytes, as stored for names and string literals.
struct Str {
  u32 len;
  u8 s[4];
};

// ---------------------------------------------------------------------------
// Tables that are emptied in constant time: a slot counts only while its
// stamp equals the table's current one. One that was large for a while uses less of
// its memory each time that it is emptied: few entries among very many places would
// each be in no cache.
FORCE_INLINE u32 mask_when_empty(u32 mask, u32 count, u32 least) {
  return mask > least && count < mask / 16 ? mask >> 1 : mask;
}

// Map from a u64 key to a u32 value.
struct GenMap {
  struct Slot { u64 k; u32 gen; u32 v; };
  Slot* t = nullptr;
  u32 mask = 0;
  u32 room = 0;      // the mask for all places that there are
  u32 count = 0;
  u32 gen = 1;
  GenMap() {}
  GenMap(const GenMap&) = delete;
  GenMap& operator=(const GenMap&) = delete;
  ~GenMap() { xfree(t); }
  void clear();
  void grow();
  FORCE_INLINE u32* find(u64 k) {
    if (UNLIKELY(!t)) return nullptr;
    u32 i = (u32)mix64(k) & mask;
    for (;;) {
      Slot& s = t[i];
      if (s.gen != gen) return nullptr;
      if (s.k == k) return &s.v;
      i = (i + 1) & mask;
    }
  }
  // The slot for k; *found says whether it was there. A new slot's value is
  // for the caller to set.
  FORCE_INLINE u32* slot(u64 k, bool* found) {
    if (UNLIKELY((u64)(count + 1) * 2 > (u64)mask)) grow();
    u32 i = (u32)mix64(k) & mask;
    for (;;) {
      Slot& s = t[i];
      if (s.gen != gen) {
        s.gen = gen;
        s.k = k;
        count++;
        *found = false;
        return &s.v;
      }
      if (s.k == k) { *found = true; return &s.v; }
      i = (i + 1) & mask;
    }
  }
  void put(u64 k, u32 v) { bool f; *slot(k, &f) = v; }
  bool has(u64 k) { return find(k) != nullptr; }
};

// Set of u32 ids found by a hash the caller computes and an equality the
// caller supplies: the table for hash-consing.
struct IdTable {
  struct Slot { u32 gen; u32 v; };
  Slot* t = nullptr;
  u32 mask = 0;
  u32 room = 0;
  u32 count = 0;
  u32 gen = 1;
  IdTable() {}
  IdTable(const IdTable&) = delete;
  IdTable& operator=(const IdTable&) = delete;
  ~IdTable() { xfree(t); }
  void clear();
  void init(u32 cap_pow2);
  // Twice as many places, all of them empty, and the old ones for the caller to free.
  Slot* twice(u32* old_gen);
  // The id whose entry satisfies eq, or NONE. *where is the slot to give to
  // add() if it is absent.
  template <class Eq> FORCE_INLINE u32 find(u64 h, Eq&& eq, u32* where) const {
    u32 i = (u32)h & mask;
    for (;;) {
      const Slot& s = t[i];
      if (s.gen != gen) { *where = i; return NONE; }
      if (eq(s.v)) return s.v;
      i = (i + 1) & mask;
    }
  }
  // Add id at the slot find() gave. rehash(id) must give the hash of an id
  // already in the table; it is used when the table grows.
  template <class Rehash> FORCE_INLINE void add(u32 where, u32 id, Rehash&& rehash) {
    t[where].gen = gen;
    t[where].v = id;
    if (UNLIKELY((u64)(++count) * 2 > (u64)mask)) {
      const u32 old_cap = mask + 1;
      u32 g;
      Slot* const old = twice(&g);
      for (u32 i = 0; i < old_cap; i++) {
        if (old[i].gen != g) continue;
        u32 j = (u32)rehash(old[i].v) & mask;
        while (t[j].gen == gen) j = (j + 1) & mask;
        t[j].gen = gen;
        t[j].v = old[i].v;
      }
      xfree(old);
    }
  }
};
