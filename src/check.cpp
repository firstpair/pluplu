// Checking a whole export.
//
// Before any declaration is checked the file as a whole is looked at: what
// its prelude lets the kernel compute natively (prelude.h), and whether its
// declarations could be replayed one after the other at all (order.h).
//
// Then the workers share the records out (see below). The fast kernel (fast.h)
// tries each axiom, definition, theorem and opaque constant; what it does not
// accept, and every inductive block and quotient constant, is for the
// reference kernel (ref.h), which alone rejects. One rejected declaration
// rejects the file at once. One that could not be decided declines the file,
// unless another one is rejected.
#include "check.h"
#include "fast.h"
#include "order.h"
#include "prelude.h"
#include "ref.h"
#include <algorithm>
#include <atomic>
#include <pthread.h>
#include <time.h>
#include <unistd.h>

static std::atomic<bool> g_declined{false};
static bool g_verbose = false;
static bool g_quot_init = false;
static size_t g_stack_bytes = 0;
static u32 g_only_task = NONE;
static bool g_fast = true;
static bool g_ordered = false;    // every record comes after what it names

[[noreturn]] static void reject_now(const Decl* d, const char* msg) {
  if (g_verbose) {
    char* n = d ? name_to_string(d->name) : nullptr;
    fprintf(stderr, "rejected: %s: %s\n", n ? n : "?", msg);
    fflush(stderr);
  }
  _exit(EXIT_REJECT);
}

// ---------------------------------------------------------------------------
// Workers.

struct WhyCount { const char* why; u64 n; u64 ns; };

// One worker's kernels and what it saw. Only the worker writes to it; the
// totals are formed after all have ended.
struct WorkerState {
  u32 index = 0;
  u32 at = 0, to = 0;                // the records it checks next while the file is read
  bool early = false;                // F was made then
  u64 usual_steps = 0;
  u64 early_n = 0, early_left = 0;   // records it accepted then, and gave up
  u64 records = 0, record_sum = 0;   // how many it has checked, and the sum of their numbers
  RK* K = nullptr;
  FK* F = nullptr;
  // -v: CPU time and number of records by kind of declaration (7: blocks)
  u64 kind_ns[8] = {}, kind_n[8] = {};
  u64 slowest_ns = 0;
  u32 slowest_task = NONE;
  // -v: why the fast kernel gave up, and what it and then the reference
  // kernel spent on those records
  WhyCount why[64];
  u32 nwhy = 0;
  u64 gave_up_ns = 0, retry_ns = 0;
  // -v: records only the reference kernel may check, and of them the blocks
  // whose types the fast kernel saw to
  u64 ref_only_n = 0, ref_only_ns = 0;
  u64 typed_n = 0, typed_ns = 0;
};

static u64 cpu_ns() {
  struct timespec ts;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
  return (u64)ts.tv_sec * 1000000000ull + (u64)ts.tv_nsec;
}

static void note_why(WhyCount* tab, u32* n, const char* why, u64 k, u64 ns) {
  for (u32 i = 0; i < *n; i++) {
    if (tab[i].why == why || strcmp(tab[i].why, why) == 0) {
      tab[i].n += k;
      tab[i].ns += ns;
      return;
    }
  }
  if (*n < 64) tab[(*n)++] = WhyCount{why, k, ns};
}

// Is this record for the fast kernel to try?
static bool for_fast_kernel(u32 t) {
  const Task& T = G.tasks[t];
  if (T.kind != TK_DECL || T.careful) return false;
  const Decl& d = G.decls[T.first];
  return d.safety == SAFE && d.kind <= DK_OPAQUE;
}
static bool fast_may_check(const WorkerState& W, u32 t) { return W.F && for_fast_kernel(t); }

// How much of an inductive block the fast kernel finds well typed.
static u32 fast_typed(WorkerState& W, u32 t) {
  return W.F && g_ordered && G.tasks[t].kind == TK_INDUCT ? W.F->check_block(t) : 0;
}

static void check_by_kernels(WorkerState& W, u32 t) {
  RK& K = *W.K;
  try {
    bool fast = fast_may_check(W, t);
    if (LIKELY(!g_verbose)) {
      if (fast && W.F->check_decl(&G.decls[G.tasks[t].first])) return;
      K.check_task(t, fast_typed(W, t));
      return;
    }
    const Task& T = G.tasks[t];
    u64 t0 = cpu_ns();
    bool done = fast && W.F->check_decl(&G.decls[T.first]);
    const u32 typed = fast_typed(W, t);
    u64 t1 = cpu_ns();
    if (fast && !done) {
      const char* why = W.F->why ? W.F->why : "?";
      note_why(W.why, &W.nwhy, why, 1, t1 - t0);
      W.gave_up_ns += t1 - t0;
      if (g_trace) {
        char* n = name_to_string(G.decls[T.first].name);
        fprintf(stderr, "fast kernel gave up after %.3fs: %s: %s\n", (double)(t1 - t0) * 1e-9, n, why);
        free(n);
      }
    }
    if (!done) K.check_task(t, typed);
    u64 t2 = cpu_ns();
    if (fast) {
      if (!done) W.retry_ns += t2 - t1;
    } else {
      W.ref_only_n++;
      W.ref_only_ns += t2 - t1;
      W.typed_n += typed == 3;
      W.typed_ns += t1 - t0;
    }
    u32 k = T.kind == TK_INDUCT ? 7 : G.decls[T.first].kind;
    W.kind_ns[k] += t2 - t0;
    W.kind_n[k]++;
    if (t2 - t0 > W.slowest_ns) {
      W.slowest_ns = t2 - t0;
      W.slowest_task = t;
    }
  } catch (KernelError& e) {
    reject_now(K.failed_decl, e.msg);
  }
}

static void run_task(WorkerState& W, u32 t) {
  RK& K = *W.K;
  K.failed_decl = nullptr;
  if (LIKELY(!attempt(g_escape, [&] { check_by_kernels(W, t); }))) return;
  if (g_verbose) {
    char* n = K.failed_decl ? name_to_string(K.failed_decl->name) : nullptr;
    fprintf(stderr, "declined: %s: %s\n", n ? n : "?", g_decline_msg);
    free(n);
  }
  g_declined.store(true);
}

// ---------------------------------------------------------------------------
// Testing: both kernels on every record (PLU_BOTH=1).
//
// Nothing stops at the first rejection, and each kernel's answer to each
// record is kept. The fast kernel accepting what the reference kernel rejects
// is a disagreement, unless the record stands on a rejected one: what the
// kernels make of declarations that are wrong proves nothing.

static bool g_both = false;
enum : u8 { R_NONE = 0, R_ACCEPT, R_GAVE_UP, R_REJECT, R_DECLINE, R_SKIP };
struct BothRow {
  std::atomic<u8> fast{R_NONE}, ref{R_NONE};
  const char* msg = nullptr;
};
static BothRow* g_rows = nullptr;

static u8 ref_answer(RK& K, u32 t, const char** msg, u32 typed = 0) {
  K.failed_decl = nullptr;
  u8 r = R_DECLINE;
  const bool left = attempt(g_escape, [&] {
    try {
      K.check_task(t, typed);
      r = R_ACCEPT;
    } catch (KernelError& e) {
      *msg = e.msg;
      r = R_REJECT;
    }
  });
  return left ? (u8)R_DECLINE : r;
}

// The fast kernel's answer, if the record is for it to try. A block is accepted
// if the reference kernel accepts it relying on the types found by the fast one.
static u8 fast_answer(WorkerState& W, u32 t) {
  if (G.tasks[t].early) return R_ACCEPT;
  if (fast_may_check(W, t)) return W.F->check_decl(&G.decls[G.tasks[t].first]) ? R_ACCEPT : R_GAVE_UP;
  const u32 typed = fast_typed(W, t);
  const char* msg;
  if (!typed) return R_NONE;
  return ref_answer(*W.K, t, &msg, typed) == R_ACCEPT ? R_ACCEPT : R_GAVE_UP;
}

static bool stands_on_rejected(u32 t, bool direct = false);
static std::atomic<bool> g_has_rejection{false};

static void run_both(WorkerState& W, u32 t) {
  BothRow& R = g_rows[t];
  // Before the first rejection there is nothing to skip. Outside file
  // order a dependency can have passed before its own dependency failed.
  if (g_has_rejection.load() && stands_on_rejected(t, g_ordered)) {
    R.ref.store(R_SKIP);
    return;
  }
  R.fast.store(fast_answer(W, t));
  const u8 r = ref_answer(*W.K, t, &R.msg);
  R.ref.store(r);
  if (r == R_REJECT) g_has_rejection.store(true);
}

// Does the record stand, by however many steps, on one that was not accepted?
static bool stands_on_rejected(u32 t, bool direct) {
  GenMap seen;
  Vec<u32> work;
  work.push(t);
  while (work.n) {
    u32 x = work.pop();
    if (seen.has(x + 1ull)) continue;
    seen.put(x + 1ull, 1);
    if (x != t) {
      u8 r = g_rows[x].ref.load();
      if (r == R_REJECT || r == R_SKIP) return true;
      if (direct) continue;
    }
    Vec<u32> deps;
    record_deps(x, deps);
    for (u32 i = 0; i < deps.n; i++) work.push(G.decls[deps[i]].task);
  }
  return false;
}

static void new_fast_kernel(WorkerState& W) {
  W.F = new FK();
  W.F->init();
  W.F->format = G.format;
  W.F->quot_init = g_quot_init;
}
static void new_kernels(WorkerState& W) {
  W.K = new RK();
  W.K->init();
  W.K->format = G.format;
  W.K->quot_init = g_quot_init;
  if (W.F) {   // from the time when the file was read
    W.F->step_limit = W.usual_steps;
    W.F->quot_init = g_quot_init;
    W.F->start_over();
  } else if (g_fast) {
    new_fast_kernel(W);
  }
}

struct Fresh { u32 task; u8 fast, ref; const char* msg; };
static void* fresh_thread(void* p) {
  // One record again, by kernels that have seen nothing else.
  Fresh& f = *(Fresh*)p;
  set_stack_limit(g_stack_bytes);
  WorkerState W;
  new_kernels(W);
  f.fast = fast_answer(W, f.task);
  f.ref = ref_answer(*W.K, f.task, &f.msg);
  return nullptr;
}

static int report_both(const pthread_attr_t* attr) {
  u64 fast = 0, agreed = 0, gave_up = 0, rejected = 0, skipped = 0, undecided = 0, disagree = 0, tainted = 0;
  for (u32 t = 0; t < G.ntasks; t++) {
    const BothRow& R = g_rows[t];
    u8 f = R.fast.load(), r = R.ref.load();
    fast += f == R_ACCEPT;
    agreed += f == R_ACCEPT && r == R_ACCEPT;
    gave_up += f == R_GAVE_UP && r == R_ACCEPT;
    rejected += r == R_REJECT;
    skipped += r == R_SKIP;
    undecided += r == R_DECLINE;
    if (r != R_REJECT || (!g_verbose && f != R_ACCEPT)) continue;
    char* n = name_to_string(G.decls[G.tasks[t].first].name);
    if (f == R_ACCEPT && r == R_REJECT) {
      if (stands_on_rejected(t)) {
        tainted++;
        fprintf(stderr, "no evidence: record %u, %s, stands on a rejected one; reference kernel: %s\n", t, n, R.msg);
      } else {
        disagree++;
        fprintf(stderr, "DISAGREE: record %u: the fast kernel accepts %s; reference kernel: %s\n", t, n, R.msg);
        Fresh again{t, R_NONE, R_NONE, nullptr};
        pthread_t th;
        if (pthread_create(&th, attr, fresh_thread, &again) == 0) {
          pthread_join(th, nullptr);
          fprintf(stderr, "  alone, the fast kernel %s it and the reference kernel %s it\n",
                  again.fast == R_ACCEPT ? "accepts" : "gives up on", again.ref == R_ACCEPT ? "accepts" : "rejects");
        }
      }
    } else if (r == R_REJECT && g_verbose) {
      fprintf(stderr, "rejected: record %u: %s: %s\n", t, n, R.msg);
    }
    free(n);
  }
  // tools/fuzz.py reads this line.
  fprintf(stderr,
          "both: %u records, %llu accepted by the fast kernel, %llu by both, %llu given up by the fast kernel "
          "and accepted, %llu rejected, %llu skipped, %llu undecided, %llu disagreements, %llu without evidence\n",
          G.ntasks, (unsigned long long)fast, (unsigned long long)agreed, (unsigned long long)gave_up,
          (unsigned long long)rejected, (unsigned long long)skipped, (unsigned long long)undecided,
          (unsigned long long)disagree, (unsigned long long)tainted);
  if (disagree) return EXIT_DISAGREE;
  if (rejected) return EXIT_REJECT;
  if (undecided) return EXIT_DECLINE;
  return EXIT_ACCEPT;
}

// ---------------------------------------------------------------------------

// Who checks what.
//
// Records that stand together in the file have much in common. So a worker
// takes a run of them and goes through it in order. All workers are to be done
// at the same time, but how long a record takes shows only when it is checked:
// how many rows the file defines for it is no more than a fair guess. Hence
//
//  - runs are measured in rows, and are shorter towards the end;
//  - who finds no run any more takes half of what another worker has left;
//  - the largest records go first, since of a single one there is no half.
//
// But one worker keeps to the order of the file. In a bad file what comes
// later may keep a kernel busy for ever, until somebody gets to what is wrong.

static FORCE_INLINE u32 rows_before(u32 t) { return t ? G.tasks[t - 1].rows_end : 0; }
static FORCE_INLINE u32 rows_of(u32 t) { return G.tasks[t].rows_end - rows_before(t); }

static std::atomic<u32> g_next{0};         // records from here on are in no run yet
static u32 g_shares = 1;                   // a run has this part of the rows that are left
static Vec<u32> g_large;                   // the largest records, larger ones first
static std::atomic<u32> g_next_large{0};
static bool g_backwards = false;           // testing: all records are there, last one first

// What is left of a worker's run: its next record, and above bit 32 the end.
struct alignas(64) Run {
  std::atomic<u64> left{0};
};
static Run* g_runs = nullptr;
static u32 g_nruns = 0;

static const u32 LARGE_ROWS = 1u << 14;   // so many rows make a record large

// Testing: PLU_LARGE=1 has all but one worker check the records by size, and
// PLU_LARGE=0 every worker from the last one to the first.
static u32 large_rows() {
  const char* const s = getenv("PLU_LARGE");
  return s ? (u32)strtoul(s, nullptr, 10) : LARGE_ROWS;
}

static void share_out(u32 threads) {
  g_shares = 8 * threads;
  g_runs = new Run[threads];
  g_nruns = threads;
  const char* s = getenv("PLU_LARGE");
  const u32 large = large_rows();
  g_backwards = !large;
  if (!g_backwards && (threads == 1 || (g_both && !s))) return;
  for (u32 t = 0; t < G.ntasks; t++) {
    if (LIKELY(rows_of(t) < large)) continue;
    G.tasks[t].large = 1;
    g_large.push(t);
  }
  std::sort(g_large.d, g_large.d + g_large.n, [](u32 a, u32 b) {
    const u32 x = rows_of(a), y = rows_of(b);
    return g_backwards ? a > b : x != y ? x > y : a < b;
  });
}

// A large record is on the list and in a run: it is for who gets there first.
static bool begin_large(u32 t) { return !__atomic_exchange_n(&G.tasks[t].begun, (u8)1, __ATOMIC_RELAXED); }

// Where records from lo on have as many rows as this; after hi at the latest.
static u32 with_rows(u32 lo, u32 hi, u64 rows) {
  const u64 to = rows_before(lo) + rows;
  u32 a = lo + 1;
  while (a < hi) {
    const u32 mid = a + (hi - a) / 2;
    if (rows_before(mid) >= to) hi = mid;
    else a = mid + 1;
  }
  return a;
}

static bool take_run(Run& mine) {
  u32 lo = g_next.load(std::memory_order_relaxed), hi;
  do {
    if (lo >= G.ntasks) return false;
    const u32 most = G.ntasks - lo < 4096 ? G.ntasks : lo + 4096;
    hi = with_rows(lo, most, (rows_before(G.ntasks) - rows_before(lo)) / g_shares);
  } while (!g_next.compare_exchange_weak(lo, hi));
  mine.left.store((u64)hi << 32 | lo);
  return true;
}

static bool take_half(Run& mine) {
  for (;;) {
    Run* from = nullptr;
    u64 r = 0, most = 0;
    for (u32 i = 0; i < g_nruns; i++) {
      const u64 x = g_runs[i].left.load(std::memory_order_relaxed);
      const u32 lo = (u32)x, hi = (u32)(x >> 32);
      if (lo >= hi) continue;
      const u64 rows = (u64)1 + rows_before(hi) - rows_before(lo);
      if (rows > most) {
        most = rows;
        from = &g_runs[i];
        r = x;
      }
    }
    if (!from) return false;
    const u32 lo = (u32)r, hi = (u32)(r >> 32);
    const u32 mid = hi - lo == 1 ? lo : with_rows(lo, hi - 1, most / 2);
    if (from->left.compare_exchange_strong(r, (u64)mid << 32 | lo)) {
      mine.left.store((u64)hi << 32 | mid);
      return true;
    }
  }
}

static u32 next_record(Run& mine) {
  do {
    u64 r = mine.left.load(std::memory_order_relaxed);
    while ((u32)r < (u32)(r >> 32))
      if (mine.left.compare_exchange_weak(r, r + 1)) return (u32)r;
  } while (take_run(mine) || take_half(mine));
  return NONE;
}

// The rows that the file defines for a record lie together, and are mostly in
// no cache when it is its turn. So they are asked for two records ahead, and
// one record ahead what they are made of, which may be anywhere. Of very many
// only the last, which are read first.
static const u32 AHEAD_ROWS = 512;
static FORCE_INLINE bool rows_ahead(u32 t, u32 ntasks, u32* from, u32* to) {
  if (t >= ntasks || G.tasks[t].rows_end > G.nnodes || G.tasks[t].early) return false;
  *to = G.tasks[t].rows_end;
  *from = rows_before(t);
  if (*to - *from > AHEAD_ROWS) *from = *to - AHEAD_ROWS;
  return true;
}
static void fetch_rows(u32 t, u32 ntasks) {
  u32 from, to;
  if (!rows_ahead(t, ntasks, &from, &to)) return;
  for (const char *p = (const char*)&G.nodes[row_at(to)], *e = (const char*)&G.nodes[row_at(from)]; p > e; p -= 64)
    __builtin_prefetch(p - 1);
  __builtin_prefetch(&G.decls[G.tasks[t].first]);
}
static void fetch_parts(u32 t, u32 ntasks) {
  u32 from, to;
  if (!rows_ahead(t, ntasks, &from, &to)) return;
  const Rows nodes = G.nodes;
  for (u32 i = to; i-- > from;) {
    const Row& r = nodes[row_at(i)];
    __builtin_prefetch(&nodes[r.a]);   // no matter if these are no rows
    __builtin_prefetch(&nodes[r.b]);
  }
}

static void worker(void* arg) {
  WorkerState& W = *(WorkerState*)arg;
  auto run = [&](u32 t) {
    W.records++;
    W.record_sum += t;
    if (G.tasks[t].early && !g_both) return;
    if (UNLIKELY(!W.K)) new_kernels(W);
    if (g_both) run_both(W, t);
    else run_task(W, t);
  };
  if (g_only_task != NONE) {
    run(g_only_task);
    return;
  }
  if (W.index || g_backwards)
    for (u32 i; (i = g_next_large.fetch_add(1)) < g_large.n;)
      if (begin_large(g_large[i])) run(g_large[i]);
  Run& mine = g_runs[W.index];
  for (u32 t; (t = next_record(mine)) != NONE;) {
    fetch_rows(t + 2, G.ntasks);
    fetch_parts(t + 1, G.ntasks);
    if (UNLIKELY(G.tasks[t].large) && !begin_large(t)) continue;
    run(t);
  }
}

static void print_totals(WorkerState* ws, int n) {
  static const char* kn[8] = {"axiom", "def", "thm", "opaque", "quot", "induct", "ctor", "block"};
  u64 kind_ns[8] = {}, kind_n[8] = {};
  WorkerState sum;
  FastStats f;
  for (int i = 0; i < n; i++) {
    const WorkerState& W = ws[i];
    for (int k = 0; k < 8; k++) {
      kind_ns[k] += W.kind_ns[k];
      kind_n[k] += W.kind_n[k];
    }
    if (W.slowest_ns > sum.slowest_ns) {
      sum.slowest_ns = W.slowest_ns;
      sum.slowest_task = W.slowest_task;
    }
    for (u32 j = 0; j < W.nwhy; j++) note_why(sum.why, &sum.nwhy, W.why[j].why, W.why[j].n, W.why[j].ns);
    sum.gave_up_ns += W.gave_up_ns;
    sum.retry_ns += W.retry_ns;
    sum.ref_only_n += W.ref_only_n;
    sum.ref_only_ns += W.ref_only_ns;
    sum.typed_n += W.typed_n;
    sum.typed_ns += W.typed_ns;
    if (W.F) f.add(W.F->totals());
  }
  fprintf(stderr, "cpu by kind:");
  for (int k = 0; k < 8; k++)
    if (kind_n[k]) fprintf(stderr, " %s %.2fs/%llu", kn[k], (double)kind_ns[k] * 1e-9, (unsigned long long)kind_n[k]);
  fprintf(stderr, "\n");
  fprintf(stderr, "reference kernel only: %llu records, %.2fs; before, the fast kernel typed %llu blocks in %.2fs\n",
          (unsigned long long)sum.ref_only_n, (double)sum.ref_only_ns * 1e-9, (unsigned long long)sum.typed_n,
          (double)sum.typed_ns * 1e-9);
  if (g_fast) {
    fprintf(stderr, "fast kernel: %llu accepted, %llu given up after %.2fs (then %.2fs in the reference kernel)\n",
            (unsigned long long)f.accepted, (unsigned long long)f.fallbacks, (double)sum.gave_up_ns * 1e-9,
            (double)sum.retry_ns * 1e-9);
    for (u32 i = 0; i < sum.nwhy; i++)
      fprintf(stderr, "  given up: %llu in %.2fs: %s\n", (unsigned long long)sum.why[i].n,
              (double)sum.why[i].ns * 1e-9, sum.why[i].why);
    f.print();
  }
  if (sum.slowest_task != NONE) {
    char* nm = name_to_string(G.decls[G.tasks[sum.slowest_task].first].name);
    fprintf(stderr, "slowest: %s %.3fs\n", nm, (double)sum.slowest_ns * 1e-9);
    free(nm);
  }
}

// ---------------------------------------------------------------------------

// Threads say when they are done, so that nobody waits for more than that:
// giving a deep stack back takes time, and the program is about to end.
static pthread_mutex_t g_mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_change = PTHREAD_COND_INITIALIZER;
static int g_running = 0;

struct Start { void (*run)(void*); void* arg; };
static void* started(void* p) {
  const Start s = *(Start*)p;
  delete (Start*)p;
  set_stack_limit(g_stack_bytes);
  s.run(s.arg);
  pthread_mutex_lock(&g_mutex);
  g_running--;
  pthread_cond_signal(&g_change);
  pthread_mutex_unlock(&g_mutex);
  return nullptr;
}
static bool start_thread(const pthread_attr_t* attr, void (*run)(void*), void* arg) {
  pthread_t th;
  pthread_mutex_lock(&g_mutex);
  g_running++;
  pthread_mutex_unlock(&g_mutex);
  if (pthread_create(&th, attr, started, new Start{run, arg}) == 0) return true;
  pthread_mutex_lock(&g_mutex);
  g_running--;
  pthread_mutex_unlock(&g_mutex);
  return false;
}
// Wait until all are done, but at most this long. Are they?
static bool all_done(u64 at_most_ns = ~0ull) {
  struct timespec to;
  if (at_most_ns != ~0ull) {
    clock_gettime(CLOCK_REALTIME, &to);
    const u64 ns = (u64)to.tv_nsec + at_most_ns;
    to.tv_sec += (time_t)(ns / 1000000000u);
    to.tv_nsec = (long)(ns % 1000000000u);
  }
  pthread_mutex_lock(&g_mutex);
  int late = 0;
  while (g_running && !late) {
    if (at_most_ns == ~0ull) pthread_cond_wait(&g_change, &g_mutex);
    else late = pthread_cond_timedwait(&g_change, &g_mutex, &to);
  }
  const bool done = !g_running;
  pthread_mutex_unlock(&g_mutex);
  return done;
}

// ---------------------------------------------------------------------------
// While the file is read.
//
// From a disk an export comes slower than eight processors can parse it. In the
// meantime the fast kernel checks records that are there. Of the declarations
// it finds those that the file has before the record and no others, as if they
// were replayed one after the other. The prelude may not be complete yet; then
// fewer operations are native, so that the kernel accepts less, never more. So
// what it accepts stands, if in the end the file turns out to be one in good
// order, with each name there once, and with all its recursors. Whatever it
// does not accept has its turn later, as if nobody had looked at it, and so has
// all that is not for the fast kernel alone.

enum : u32 { EARLY_NOT_YET, EARLY_SOON, EARLY_ON };
static std::atomic<u32> g_early{EARLY_NOT_YET};
static std::atomic<u32> g_early_next{0};     // records from here on nobody has looked at
static WorkerState* g_early_ws = nullptr;
static u32 g_early_threads = 1;
static WellKnown g_early_names;
// A record is not to keep a thread from parsing for long, and without all native
// operations one could take for ever.
static const u64 EARLY_STEPS = 1u << 17;
static u32 g_early_large = LARGE_ROWS;

// Large records and those that take more steps are put off until there is
// nothing else to do. Then at most half of the threads check them, with as many
// steps as should be done before the rest of the file is here: when it is, all
// threads wait for the last one.
static const u64 STEPS_A_CHUNK = 1u << 13, LEAST_STEPS = 1u << 18;
static const u32 MOST_PUT_OFF = 1u << 12;
static std::atomic<u32> g_put_off[MOST_PUT_OFF];   // 1 + the record
static std::atomic<u32> g_nput_off{0}, g_next_put_off{0};
static std::atomic<u32> g_at_long{0};              // threads that are at one of them
static u64 g_least_steps = LEAST_STEPS;

// Is the prelude there that nearly every record stands on? If so, find out what
// it lets the kernel compute.
static bool early_begin(u32 records) {
  static std::atomic<u32> seen{0};
  if (seen.load(std::memory_order_relaxed) == records) return false;
  u32 state = EARLY_NOT_YET;
  if (!g_early.compare_exchange_strong(state, EARLY_SOON)) return false;
  seen.store(records);
  const char* const how = getenv("PLU_COLD");
  static const char* const needed[] = {
      "Nat.land", "Nat.shiftRight", "Nat.shiftLeft", "Nat.gcd", "Nat.mod", "Nat.div", "Nat.pow", "Nat.mul", "Nat.sub",
      "Nat.add", "Nat.beq", "Nat.ble", "Quot.lift", "Quot.ind", "String", "List.cons", "Decidable.decide"};
  if (!how || how[0] != '2') {
    for (const char* s : needed) {
      const u32 name = find_name_path(s);
      if (name != NONE && G.decl_at(name) != NONE) continue;
      g_early.store(EARLY_NOT_YET);
      return false;
    }
  }
  g_early_large = large_rows();
  if (how && how[0] > '1') g_least_steps = 0;   // testing: up to the end of the file
  const Task& last = G.tasks[records - 1];
  G.ndecls = last.first + (last.kind == TK_DECL ? 1 : last.ntypes + last.nctors + last.nrecs);
  find_wellknown_names();
  g_early_names = WK;
  g_quot_init = G.has_quot.load();
  if (g_verbose) fprintf(stderr, "checking while reading, from record %u on; ", records);
  prelude_admit(g_verbose);
  g_early.store(EARLY_ON, std::memory_order_release);
  return true;
}

// False if the steps did not suffice.
static bool early_check(WorkerState& W, u32 t, u64 most_steps) {
  if (!W.F) {
    new_fast_kernel(W);
    W.usual_steps = W.F->step_limit;
  }
  Task& T = G.tasks[t];
  W.F->step_limit = W.usual_steps < most_steps ? W.usual_steps : most_steps;
  W.F->hidden_at = T.first;
  W.F->hidden_n = NONE - T.first;
  T.early = W.F->check_decl(&G.decls[T.first]);
  return T.early || W.F->steps <= W.F->step_limit;
}

static void put_off(u32 t) {
  const u32 i = g_nput_off.fetch_add(1);
  if (i < MOST_PUT_OFF) g_put_off[i].store(t + 1, std::memory_order_release);
}
static bool early_long(WorkerState& W, u64 chunks_left) {
  const u64 steps = chunks_left * STEPS_A_CHUNK;
  if (steps < g_least_steps || g_at_long.load(std::memory_order_relaxed) >= (g_early_threads + 1) / 2) return false;
  u32 i = g_next_put_off.load(std::memory_order_relaxed), next;
  do {
    if (i >= MOST_PUT_OFF || !(next = g_put_off[i].load(std::memory_order_acquire))) return false;
  } while (!g_next_put_off.compare_exchange_weak(i, i + 1));
  g_at_long.fetch_add(1);
  early_check(W, next - 1, steps > EARLY_STEPS ? steps : EARLY_STEPS);
  g_at_long.fetch_sub(1);
  W.early_n += G.tasks[next - 1].early;
  W.early_left += !G.tasks[next - 1].early;
  return true;
}

static bool early_step(u32 thread, u32 records, u64 chunks_left) {
  const u32 state = g_early.load(std::memory_order_acquire);
  if (state != EARLY_ON) return state == EARLY_NOT_YET && early_begin(records);
  WorkerState& W = g_early_ws[thread];
  if (W.at == W.to) {
    // Here too records that stand together are for one thread, as far as there
    // are enough for all.
    u32 lo = g_early_next.load(std::memory_order_relaxed), hi;
    do {
      if (lo >= records) return early_long(W, chunks_left);
      const u32 there = records - lo, share = there / (2 * g_early_threads);
      hi = lo + (there < 32 ? there : share < 32 ? 32 : share > 4096 ? 4096 : share);
    } while (!g_early_next.compare_exchange_weak(lo, hi));
    W.at = lo;
    W.to = hi;
  }
  const u32 t = W.at++;
  fetch_rows(t + 2, W.to);
  fetch_parts(t + 1, W.to);
  if (!for_fast_kernel(t)) return true;
  if (rows_of(t) >= g_early_large || !early_check(W, t, EARLY_STEPS)) {
    put_off(t);
    return true;
  }
  W.early_n += G.tasks[t].early;
  W.early_left += !G.tasks[t].early;
  return true;
}

// The whole file is known now. Does what was accepted stand?
static void confirm_early(WorkerState* ws, int threads) {
  if (g_early.load() != EARLY_ON) return;
  const bool stands = g_ordered && !G.dup_names && !G.bare_blocks;
  u32 dropped = 0;
  for (u32 t = 0; t < g_early_next.load(); t++) {
    if (!G.tasks[t].early || (stands && for_fast_kernel(t))) continue;
    G.tasks[t].early = 0;
    dropped++;
  }
  if (stands) {
    // A name that the kernel knows may have turned up only later.
    const u32 *const was = (const u32*)&g_early_names, *const is = (const u32*)&WK;
    for (u32 i = 0; i < WKI_COUNT; i++)
      if (was[i] != is[i] && G.decl_of_name[is[i]] != NONE) forget_const_info(&G.decls[G.decl_of_name[is[i]]]);
  } else {
    forget_const_infos();
  }
  u64 n = 0, left = 0;
  for (int i = 0; i < threads; i++) n += ws[i].early_n, left += ws[i].early_left;
  g_times.early = n - dropped;
  if (g_verbose) {
    const u32 off = g_nput_off.load(), at = g_next_put_off.load();
    fprintf(stderr, "while reading: %llu records accepted, %llu given up; %u put off, %u of them not begun; %u have to be checked again\n",
            (unsigned long long)n, (unsigned long long)left, off, off - at, dropped);
  }
}

// Run f for each of n threads that have stacks like the workers'.
static void run_deep(u32 n, void (*f)(void*, u32), void* arg) {
  struct One { void (*f)(void*, u32); void* arg; u32 t; };
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  if (pthread_attr_setstacksize(&attr, g_stack_bytes) != 0) decline("cannot set the thread stack size");
  for (u32 t = 0; t < n; t++) {
    auto go = [](void* p) {
      const One one = *(One*)p;
      delete (One*)p;
      one.f(one.arg, one.t);
    };
    One* const one = new One{f, arg, t};
    if (start_thread(&attr, go, one)) continue;
    delete one;
    if (!t) decline("cannot start a thread");
    break;
  }
  all_done();
}

// The first thread finds out what there is to know before any record is checked,
// on a stack as deep as a worker's, and then is a worker itself.
struct First {
  int threads;
  WorkerState* ws;
  bool ready = false;      // for the others
  bool searched = false;   // for a circle
  bool circle = false;
};
static void first_thread(void* p) {
  First& F = *(First*)p;
  supply_recursors(g_quot_init, g_verbose);
  CHECK(!G.decl_cap || G.ndecls <= G.decl_cap);   // see const_info
  // What this export's prelude lets the kernel compute natively.
  prelude_admit(g_verbose);

  // Could the declarations be replayed one after the other? Settled first:
  // definitions that unfold into each other would keep a kernel busy for ever.
  double t0 = now_seconds();
  const bool ordered = g_ordered = file_order_is_replayable(F.threads);
  double t1 = now_seconds();
  confirm_early(F.ws, F.threads);
  if (!ordered || getenv("PLU_SEARCH")) {
    F.searched = true;
    if (g_only_task == NONE && has_cycle()) {
      if (g_verbose) fprintf(stderr, "rejected: declarations refer to each other in a circle\n");
      F.circle = true;
      return;
    }
  }
  if (g_verbose) {
    u32 careful = 0, plain = 0;
    for (u32 i = 0; i < G.ntasks; i++) {
      if (G.tasks[i].kind != TK_DECL) continue;
      plain++;
      careful += G.tasks[i].careful;
    }
    fprintf(stderr, "order %.3fs: %s; %u of %u plain records are for the reference kernel only", t1 - t0,
            ordered ? "every record comes after what it names" : "out of order", careful, plain);
    if (F.searched) fprintf(stderr, "; search for a circle %.3fs", now_seconds() - t1);
    fprintf(stderr, "\n");
  }

  if (g_both) g_rows = new BothRow[G.ntasks ? G.ntasks : 1];
  share_out((u32)F.threads);
  pthread_mutex_lock(&g_mutex);
  F.ready = true;
  pthread_cond_signal(&g_change);
  pthread_mutex_unlock(&g_mutex);
  worker(&F.ws[0]);
}

static void take_options(const CheckOptions& opt) {
  g_verbose = opt.verbose;
  g_trace = getenv("PLU_TRACE") != nullptr;
  g_stack_bytes = opt.stack_bytes;
  if (const char* f = getenv("PLU_FAST")) g_fast = f[0] != '0';
  if (const char* f = getenv("PLU_BOTH")) g_both = f[0] != '0';
  if (g_both && !g_fast) decline("PLU_BOTH compares the two kernels: PLU_FAST=0 leaves only one");
}

const Meanwhile* check_meanwhile(const CheckOptions& opt) {
  take_options(opt);
  if (!g_fast || opt.only) return nullptr;
  const int threads = opt.threads < 1 ? 1 : opt.threads;
  g_early_threads = (u32)threads;
  g_early_ws = new WorkerState[threads];
  for (int i = 0; i < threads; i++) g_early_ws[i].index = (u32)i;
  static Meanwhile m;
  m.run = run_deep;
  m.step = early_step;
  return &m;
}

int check_export(const CheckOptions& opt) {
  take_options(opt);
  g_quot_init = G.has_quot.load();
  int threads = opt.threads < 1 ? 1 : opt.threads;
  if (opt.only) {
    u32 name = find_name_path(opt.only);
    const Decl* d = name == NONE ? nullptr : stored_decl(name);
    if (!d) {
      fprintf(stderr, "no safe declaration named %s\n", opt.only);
      return EXIT_DECLINE;
    }
    g_only_task = d->task;
    threads = 1;
  }
  if ((u32)threads > G.ntasks) threads = G.ntasks ? (int)G.ntasks : 1;

  pthread_attr_t attr;
  pthread_attr_init(&attr);
  if (pthread_attr_setstacksize(&attr, opt.stack_bytes) != 0) decline("cannot set the thread stack size");
  WorkerState* ws = g_early_ws;
  if (!ws) {
    ws = new WorkerState[threads];
    for (int i = 0; i < threads; i++) ws[i].index = (u32)i;
  }
  First F{threads, ws};
  if (!start_thread(&attr, first_thread, &F)) decline("cannot start a thread");
  pthread_mutex_lock(&g_mutex);
  while (g_running && !F.ready) pthread_cond_wait(&g_change, &g_mutex);
  pthread_mutex_unlock(&g_mutex);
  if (F.circle) return EXIT_REJECT;
  // With a small file the first one may be done before another has begun.
  const u64 WAIT_NS = 300000;
  if (G.nnodes >= (1u << 16) || !all_done(WAIT_NS))
    for (int i = 1; i < threads; i++)
      if (!start_thread(&attr, worker, &ws[i])) break;
  all_done();

  // Nothing is accepted unless every record has had its turn, and only one.
  u64 records = 0, record_sum = 0;
  for (int i = 0; i < threads; i++) {
    records += ws[i].records;
    record_sum += ws[i].record_sum;
  }
  if (g_only_task == NONE && (records != G.ntasks || record_sum != (u64)G.ntasks * (G.ntasks - 1ull) / 2))
    decline("the records were not shared out as they should be");

  bool forward = false;
  for (int i = 0; i < threads; i++) forward |= ws[i].K && ws[i].K->saw_forward_ref;
  if (g_verbose && !g_both) print_totals(ws, threads);
  if (forward && !F.searched && g_only_task == NONE) {
    // The order of the file said this could not be.
    if (g_verbose) fprintf(stderr, "a lookup reached forward in an ordered file\n");
    if (has_cycle()) return EXIT_REJECT;
  }
  if (g_both) return report_both(&attr);
  if (g_declined.load()) return EXIT_DECLINE;
  return EXIT_ACCEPT;
}
