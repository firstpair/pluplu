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
#include "kernel.h"
#include "meter.h"
#include "order.h"
#include "prelude.h"
#include "ref.h"
#include <algorithm>
#include <atomic>
#include <math.h>
#include <mutex>
#include <pthread.h>
#include <sys/mman.h>
#include <sys/resource.h>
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

// Which setting is best depends on the processor and on what else runs there, and
// two runs differ by more than two settings do. So one run can try several.
// PLU_TRIAL=3*64/0 has every worker draw a way anew for each 64 records, the first
// one three times as often as the other. What the records take is added up for each
// way by itself. No way changes what a kernel does, only when.
struct Way {
  u32 soon = 64;                     // FastKernel::soon; 0: new memory isn't asked for before it is written
};
struct Trial {
  static const u32 WAYS = 8, PARTS = 16;
  static const u32 BLOCK = 64;       // records
  static const u32 SETTLE = 8;       // the first ones of a block had the way before it, and are left out,
  // Left out are also the few very long records, which would decide it by themselves, and
  // those during which the thread seems to have been away: a step takes about 200 ns. To
  // go by the time alone would favour the slower ways.
  static const u32 LONG = 1u << 14;  // steps
  static bool away(u64 steps, u64 ns) { return ns > 200000 + 1500 * steps; }
  struct Sum {
    u64 records, rows, steps, ns;
    void add(const Sum& s) {
      records += s.records;
      rows += s.rows;
      steps += s.steps;
      ns += s.ns;
    }
  };
  Way way[WAYS];
  u32 weight[WAYS] = {};
  u32 n = 0, all = 0;                // ways, and their weights together
  // PLU_TRIAL_OPEN=786432,196608: sizes of the store of open values, in units of 8
  // bytes, the largest first. Here what counts is what a row takes, since a smaller
  // store takes more steps.
  u32 limit[FastKernel::LIMITS] = {}, nlimits = 0;
  bool read_limits(const char* s) {
    while (nlimits < FastKernel::LIMITS) {
      char* e;
      const u32 x = (u32)strtoul(s, &e, 10);
      if (e == s || x < 1u << 10 || (nlimits && x > limit[0])) return false;
      limit[nlimits++] = x;
      if (!*e) return true;
      if (*e != ',') return false;
      s = e + 1;
    }
    return false;
  }
  bool read(const char* s) {
    while (n < WAYS) {
      char* e;
      unsigned long w = strtoul(s, &e, 10);
      if (e != s && *e == '*') s = e + 1;
      else w = 1;
      way[n].soon = (u32)strtoul(s, &e, 10);
      if (e == s || w < 1 || w > 1000) return false;
      s = e;
      weight[n++] = (u32)w;
      all += (u32)w;
      if (!*s) return true;
      if (*s++ != '/') return false;
    }
    return false;
  }
};
static Way g_way;                    // PLU_SOON
static Trial g_trial;                // PLU_TRIAL

// One worker's kernels and what it saw. Only the worker writes to it; the
// totals are formed after all have ended.
struct WorkerState {
  u32 index = 0;
  u32 at = 0, to = 0;                // the records it checks next while the file is read
  bool early = false;                // F was made then
  u64 usual_steps = 0;
  u64 early_n = 0, early_left = 0;   // records it accepted then, and gave up
  u64 early_blocks = 0;              // of those that it accepted
  u64 records = 0, record_sum = 0;   // how many it has checked, and the sum of their numbers
  RK* K = nullptr;
  FastKernel* F = nullptr;
  bool ready = false;                // both are, for the records that are left when all has been read
  bool begun = false;                // a thread has begun to work through the records with it
  bool busy = false;                 // a thread is at its kernels
  // PLU_TRIAL: the way that this worker has now, for so many records more; to which
  // part of its sums they go, by which the error is told; when the record began
  u32 way = 0, part = 0, way_left = 0;
  u64 lot = 0, record_from = 0, long_ones = 0, away_ones = 0;
  Trial::Sum* tried = nullptr;       // [WAYS][PARTS], then the same for the sizes of the store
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

// A worker's kernels are for one thread at a time: a second one would reset
// what the first is in the middle of, and then no verdict of either holds. So
// who is about to use them says so, and where another is at them already the
// run ends without a verdict.
struct AtWork {
  WorkerState& W;
  explicit AtWork(WorkerState& w) : W(w) {
    if (UNLIKELY(__atomic_exchange_n(&W.busy, true, __ATOMIC_ACQ_REL))) decline("two threads at one worker's kernels");
  }
  ~AtWork() { __atomic_store_n(&W.busy, false, __ATOMIC_RELEASE); }
};
// What all kernels share is about to be settled or changed: nobody may be at one.
static void nobody_at_work(const WorkerState* ws, int threads) {
  for (int i = 0; ws && i < threads; i++)
    if (__atomic_load_n(&ws[i].busy, __ATOMIC_ACQUIRE)) decline("a kernel is at work while what all of them share changes");
}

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

enum : u8 { R_NONE = 0, R_ACCEPT, R_GAVE_UP, R_REJECT, R_DECLINE, R_SKIP };
static u8 ref_answer(RK& K, u32 t, const char** msg, u32 typed = 0);

// The kernels go by what a record says of an inductive type. In format 3.1 it
// may say something wrong, and Lean 4.37 would not notice (see `stray` in
// ref_decl.cpp). Nothing is rejected in a file with such a block, for that may
// be where the fault comes from.
static bool block_in_doubt(RK& K) {
  if (G.format >= 32) return false;
  static std::atomic<int> known{0};   // 1 no, 2 yes
  if (const int x = known.load()) return x == 2;
  const char* msg;
  bool doubt = false;
  for (u32 t = 0; t < G.ntasks && !doubt; t++)
    doubt = G.tasks[t].kind == TK_INDUCT && ref_answer(K, t, &msg) == R_DECLINE;
  known.store(doubt ? 2 : 1);
  return doubt;
}

// A small file is mostly done before another thread has begun. So the first
// worker starts the others only when it has been busy for a while, or when a
// record turns out to be long, for either kernel: it may never be done with it,
// and a later one may be wrong.
static bool g_alone = false;
static double g_alone_until = 0;
static const u32 ALONE_ROWS = 1u << 13;
static const double ALONE_SECONDS = 0.002;
static const u64 ALONE_STEPS = 1u << 13;   // in one record
static void fetch_help();

// What f finds with the fast kernel. All is well if it is `good`.
template <class T, class F> static T fast_try(FastKernel& K, T good, F&& f) {
  if (LIKELY(!g_alone)) return f();
  K.first_try = ALONE_STEPS;
  const T r = f();
  const bool more = K.steps > ALONE_STEPS;
  K.first_try = ~0ull;
  if (r == good || !more) return r;
  fetch_help();
  return f();
}

// The fast kernel's answer to a record that is for it to try.
static bool fast_accepts(WorkerState& W, u32 t) {
  return fast_try(*W.F, true, [&] { return W.F->check_decl(&G.decls[G.tasks[t].first]); });
}
// How much of an inductive block the fast kernel finds well typed.
static u32 fast_typed(WorkerState& W, u32 t) {
  if (!W.F || !g_ordered || G.tasks[t].kind != TK_INDUCT) return 0;
  return fast_try(*W.F, 3u, [&] { return W.F->check_block(t); });
}

static void check_by_kernels(WorkerState& W, u32 t) {
  RK& K = *W.K;
  try {
    bool fast = fast_may_check(W, t);
    if (LIKELY(!g_verbose)) {
      if (fast && fast_accepts(W, t)) return;
      K.check_task(t, fast_typed(W, t));
      return;
    }
    const Task& T = G.tasks[t];
    u64 t0 = cpu_ns();
    bool done = fast && fast_accepts(W, t);
    const u32 typed = fast_typed(W, t);
    u64 t1 = cpu_ns();
    if (fast && !done) {
      const char* why = W.F->why ? W.F->why : "?";
      note_why(W.why, &W.nwhy, why, 1, t1 - t0);
      W.gave_up_ns += t1 - t0;
      if (g_trace) {
        char* n = name_to_string(G.decls[T.first].name);
        fprintf(stderr, "fast kernel gave up after %.3fs: %s: %s\n", (double)(t1 - t0) * 1e-9, n, why);
        xfree(n);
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
    const Decl* const d = K.failed_decl;
    if (block_in_doubt(K)) {
      K.failed_decl = d;
      decline("%s, going by an inductive type's record that is wrong", e.msg);
    }
    reject_now(d, e.msg);
  }
}

static void run_task(WorkerState& W, u32 t) {
  RK& K = *W.K;
  K.failed_decl = nullptr;
  K.S.when_long = g_alone ? fetch_help : nullptr;
  if (LIKELY(!attempt(g_escape, [&] { check_by_kernels(W, t); }))) return;
  if (g_verbose) {
    char* n = K.failed_decl ? name_to_string(K.failed_decl->name) : nullptr;
    fprintf(stderr, "declined: %s: %s\n", n ? n : "?", g_decline_msg);
    xfree(n);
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
struct BothRow {
  std::atomic<u8> fast{R_NONE}, ref{R_NONE};
  const char* msg = nullptr;
};
static BothRow* g_rows = nullptr;

static u8 ref_answer(RK& K, u32 t, const char** msg, u32 typed) {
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
  if (!W.index) {
    tell_area("rows", G.nodes.p, (size_t)G.node_cap * sizeof(Row));
    tell_area("names", G.names, (size_t)G.name_cap * sizeof(NameEnt));
    tell_area("levels", G.levels, (size_t)G.level_cap * sizeof(LevelEnt));
    tell_area("declarations", G.decls, (size_t)G.decl_cap * sizeof(Decl));
    tell_area("declaration-of-name", G.decl_of_name, (size_t)G.nnames * 4);
    tell_area("name-index", G.name_index, ((size_t)G.name_index_mask + 1) * 8);
  }
  W.F = make_fast_kernel(W.index);
  if (UNLIKELY(g_trial.nlimits)) {   // before its stores are emptied for the first time
    memcpy(W.F->limit, g_trial.limit, sizeof g_trial.limit);
    W.F->nlimits = g_trial.nlimits;
    W.F->limit_lot = (u64)(now_seconds() * 1e9) * 0x9E3779B97F4A7C15ull + W.index;
  }
  W.F->init();
  W.F->soon = g_way.soon;
  W.F->format = G.format;
  W.F->quot_init = g_quot_init;
}
static void new_ref_kernel(WorkerState& W) {
  W.K = new RK();
  W.K->init();
  W.K->format = G.format;
  W.K->quot_init = g_quot_init;
}
static void new_kernels(WorkerState& W) {
  W.ready = true;
  if (!W.K) new_ref_kernel(W);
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
  bool doubt = false;   // as in block_in_doubt
  for (u32 t = 0; t < G.ntasks; t++) {
    const BothRow& R = g_rows[t];
    u8 f = R.fast.load(), r = R.ref.load();
    fast += f == R_ACCEPT;
    agreed += f == R_ACCEPT && r == R_ACCEPT;
    gave_up += f == R_GAVE_UP && r == R_ACCEPT;
    rejected += r == R_REJECT;
    skipped += r == R_SKIP;
    undecided += r == R_DECLINE;
    doubt |= r == R_DECLINE && G.format < 32 && G.tasks[t].kind == TK_INDUCT;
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
    xfree(n);
  }
  // tools/fuzz.py reads this line.
  fprintf(stderr,
          "both: %u records, %llu accepted by the fast kernel, %llu by both, %llu given up by the fast kernel "
          "and accepted, %llu rejected, %llu skipped, %llu undecided, %llu disagreements, %llu without evidence\n",
          G.ntasks, (unsigned long long)fast, (unsigned long long)agreed, (unsigned long long)gave_up,
          (unsigned long long)rejected, (unsigned long long)skipped, (unsigned long long)undecided,
          (unsigned long long)disagree, (unsigned long long)tainted);
  if (disagree) return EXIT_DISAGREE;
  if (rejected && !doubt) return EXIT_REJECT;
  if (undecided) return EXIT_DECLINE;
  return EXIT_ACCEPT;
}

// ---------------------------------------------------------------------------

// Who checks what.
//
// Records that stand together in the file have much in common, and what a worker
// has found out about them is gone when it goes on elsewhere. So it goes through
// a long run of them in order: with runs of 32 records eight workers take 4 to
// 10% more instructions than one does alone, with runs of 4096 about 1%. All are
// to be done at the same time, but how long a record takes shows only when it is
// checked: how many rows the file defines for it is no more than a fair guess.
// Hence
//
//  - every worker begins with a run of its own, all with the same number of rows;
//  - who is done with that takes the run of a worker that has not begun with it,
//    and when there is none, half of what another worker has left;
//  - the largest records go first, since of a single one there is no half.
//
// In a small file the first worker may be done before another has begun, so there
// all take short runs from the front. So they do with the records that were there
// while the file was read: most of these have been accepted.
//
// But one worker, the first, keeps to the order of the file. In a bad file what
// comes later may keep a kernel busy for ever, until somebody gets to what is
// wrong. Who has begun with a run gets as far as the first wrong record, if that
// is in it: nothing before that record goes on for ever, and only the back of a
// run is ever taken away. And if nobody has begun with that run the first worker
// will: before that it takes no other than those further to the front.

static FORCE_INLINE u32 rows_before(u32 t) { return t ? G.tasks[t - 1].rows_end : 0; }
static FORCE_INLINE u32 rows_of(u32 t) { return G.tasks[t].rows_end - rows_before(t); }

static std::atomic<u32> g_next{0};         // the first record that is in no run yet,
static u32 g_front = 0;                    // of those before this one; all others are in one from the start
static u32 g_shares = 1;                   // a run from the front has this part of the rows that are left there
static Vec<u32> g_large;                   // the largest records, larger ones first
static std::atomic<u32> g_next_large{0};
static bool g_backwards = false;           // testing: all records are there, last one first

// What is left of a worker's run: its next record, and above bit 32 the end.
struct alignas(64) Run {
  std::atomic<u64> left{0};
};
static Run* g_runs = nullptr;              // the runs in progress, then those that the workers begin with
static u32 g_workers = 0;
static u64 run_of(u32 lo, u32 hi) { return (u64)hi << 32 | lo; }

static const u32 LARGE_ROWS = 1u << 14;   // so many rows make a record large
// Testing: PLU_LARGE=1 has all but one worker check the records by size, and
// PLU_LARGE=0 every worker from the last one to the first.
static u32 large_rows() {
  const char* const s = getenv("PLU_LARGE");
  return s ? (u32)strtoul(s, nullptr, 10) : LARGE_ROWS;
}
static const u32 SMALL_FILE = 1u << 16;   // a file with fewer is small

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

// seen: how many records somebody has looked at while the file was read.
static void share_out(u32 threads, u32 seen) {
  g_shares = 8 * threads;
  g_workers = threads;
  g_runs = new Run[2 * threads];
  const char* const parts = getenv("PLU_PARTS");   // testing: 1 has a small file shared out like a large one
  g_front = G.nnodes >= SMALL_FILE || (parts && parts[0] == '1') ? seen : G.ntasks;
  for (u32 i = 0, lo = g_front; i < threads && lo < G.ntasks; i++) {
    const u32 hi = i + 1 == threads ? G.ntasks : with_rows(lo, G.ntasks, (rows_before(G.ntasks) - rows_before(lo)) / (threads - i));
    g_runs[threads + i].left.store(run_of(lo, hi));
    lo = hi;
  }
  const char* s = getenv("PLU_LARGE");
  const u32 large = large_rows();
  g_backwards = !large;
  if (!g_backwards && (threads == 1 || (g_both && !s))) return;
  std::mutex listing;
  in_parallel((int)threads, G.ntasks, 1u << 14, [&](u64 lo, u64 hi) {
    for (u32 t = (u32)lo; t < (u32)hi; t++) {
      if (LIKELY(rows_of(t) < large)) continue;
      G.tasks[t].large = 1;
      std::lock_guard<std::mutex> lock(listing);
      g_large.push(t);
    }
  });
  std::sort(g_large.d, g_large.d + g_large.n, [](u32 a, u32 b) {
    const u32 x = rows_of(a), y = rows_of(b);
    return g_backwards ? a > b : x != y ? x > y : a < b;
  });
}

// A large record is on the list and in a run: it is for who gets there first.
static bool begin_large(u32 t) { return !__atomic_exchange_n(&G.tasks[t].begun, (u8)1, __ATOMIC_RELAXED); }

static bool take_run(Run& mine) {
  u32 lo = g_next.load(std::memory_order_relaxed), hi;
  do {
    if (lo >= g_front) return false;
    const u32 most = g_front - lo < 4096 ? g_front : lo + 4096;
    hi = with_rows(lo, most, (rows_before(g_front) - rows_before(lo)) / g_shares);
  } while (!g_next.compare_exchange_weak(lo, hi));
  mine.left.store(run_of(lo, hi));
  return true;
}

// A run that a worker was to begin with and has not yet: this worker's own, or
// else the first one in the file.
static bool take_whole(Run& mine) {
  Run* const first = g_runs + g_workers;
  Run* from = &mine + g_workers;
  for (u32 i = 0;; from = first + i++) {
    const u64 r = from->left.load(std::memory_order_relaxed) ? from->left.exchange(0) : 0;
    if (r) {
      mine.left.store(r);
      return true;
    }
    if (i == g_workers) return false;
  }
}

static bool take_half(Run& mine) {
  for (;;) {
    Run* from = nullptr;
    u64 r = 0, most = 0;
    for (u32 i = 0; i < g_workers; i++) {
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
    if (from->left.compare_exchange_strong(r, run_of(lo, mid))) {
      mine.left.store(run_of(mid, hi));
      return true;
    }
  }
}

static u32 next_record(Run& mine) {
  do {
    u64 r = mine.left.load(std::memory_order_relaxed);
    while ((u32)r < (u32)(r >> 32))
      if (mine.left.compare_exchange_weak(r, r + 1)) return (u32)r;
  } while (take_run(mine) || take_whole(mine) || take_half(mine));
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
    nodes.fetch(r.a);   // no matter if these are no rows
    nodes.fetch(r.b);
  }
}

static void look_ahead(u32 t, u32 ntasks) {
  fetch_rows(t + 2, ntasks);
  fetch_parts(t + 1, ntasks);
}

// Is there anything for others than the first worker?
static bool work_left() {
  const u64 r = g_runs[0].left.load();
  return g_next.load() < g_front || (u32)r < (u32)(r >> 32);
}

// Which rows the file defines for the record that is being checked, and how many the
// first worker has begun: see tell_area.
#ifdef PLU_TRACE
extern "C" { u64 plu_now[1025]; }
static void tell_record(const WorkerState& W, u32 t) {
  volatile u64* const now = plu_now;
  if (W.index) return;
  const u64 n = now[1024];
  now[1024] = n + 1;
  now[n % 1024] = (u64)row_at(G.tasks[t].rows_end) << 32 | row_at(rows_before(t));
}
#else
static FORCE_INLINE void tell_record(const WorkerState&, u32) {}
#endif

// PLU_TRIAL: before a record that the fast kernel checks, and after it.
static u64 wall_ns() {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (u64)ts.tv_sec * 1000000000ull + (u64)ts.tv_nsec;
}
static NOINLINE void trial_begins(WorkerState& W) {
  if (!W.tried) {
    W.tried = new Trial::Sum[(Trial::WAYS + FastKernel::LIMITS) * Trial::PARTS]();
    W.lot = wall_ns() * 0x9E3779B97F4A7C15ull + W.index;
  }
  if (!W.way_left && g_trial.n) {
    W.way_left = Trial::BLOCK;
    W.lot = W.lot * 6364136223846793005ull + 1442695040888963407ull;
    u32 x = (u32)(W.lot >> 40) % g_trial.all;
    W.way = 0;
    while (x >= g_trial.weight[W.way]) x -= g_trial.weight[W.way++];
    W.part = (u32)(W.lot >> 33) % Trial::PARTS;
    W.F->soon = g_trial.way[W.way].soon;
  }
  W.record_from = wall_ns();
}
static NOINLINE void trial_ends(WorkerState& W, u32 t) {
  u64 ns = wall_ns() - W.record_from;
  const u32 left = W.way_left;
  if (left) W.way_left--;
  if (const u64 x = W.F->emptying) {
    // The store was emptied before this record. That is for the size it had until then.
    W.F->emptying = 0;
    ns -= x < ns ? x : ns;
    if (!Trial::away(0, x)) W.tried[(Trial::WAYS + W.F->limit_before) * Trial::PARTS + ((W.F->emptied - 1) * 0x9E3779B1u >> 16) % Trial::PARTS].ns += x;
  }
  if (!for_fast_kernel(t)) return;
  if (W.F->steps >= Trial::LONG || Trial::away(W.F->steps, ns)) {
    if (W.F->steps >= Trial::LONG) W.long_ones++;
    else W.away_ones++;
    return;
  }
  const Trial::Sum it{1, rows_of(t), W.F->steps, ns};
  if (left && left <= Trial::BLOCK - Trial::SETTLE) W.tried[W.way * Trial::PARTS + W.part].add(it);
  if (W.F->nlimits) W.tried[(Trial::WAYS + W.F->limit_now) * Trial::PARTS + (W.F->emptied * 0x9E3779B1u >> 16) % Trial::PARTS].add(it);
}
// What each way took, by the step and by the row of the file, with the standard
// error: how much it changes when any one part of the sums is left out.
static void tell_trial(const WorkerState* ws, int threads) {
  double first = 0;
  u64 long_ones = 0, away_ones = 0;
  for (int i = 0; i < threads; i++) long_ones += ws[i].long_ones, away_ones += ws[i].away_ones;
  fprintf(stderr, "pluplu: trial by blocks of %u records, left out %llu records of more than %u steps and %llu when the thread was away\n",
          Trial::BLOCK, (unsigned long long)long_ones, Trial::LONG, (unsigned long long)away_ones);
  for (u32 w = 0; w < Trial::WAYS + g_trial.nlimits; w++) {
    if (w == g_trial.n) w = Trial::WAYS;
    if (w == Trial::WAYS + g_trial.nlimits) break;
    Trial::Sum part[Trial::PARTS] = {}, all = {};
    for (int i = 0; i < threads; i++) {
      for (u32 p = 0; ws[i].tried && p < Trial::PARTS; p++) {
        const Trial::Sum& s = ws[i].tried[w * Trial::PARTS + p];
        part[p].add(s);
        all.add(s);
      }
    }
    const auto error = [&](bool by_step) {
      double sum = 0, squares = 0;
      for (const Trial::Sum& s : part) {
        const double x = (double)(all.ns - s.ns) / (double)(by_step ? all.steps - s.steps + 1 : all.rows - s.rows + 1);
        sum += x;
        squares += x * x;
      }
      const double mean = sum / Trial::PARTS, v = squares / Trial::PARTS - mean * mean;
      return v > 0 ? sqrt(v * (Trial::PARTS - 1)) : 0.0;
    };
    const double step = (double)all.ns / (double)(all.steps + 1), row = (double)all.ns / (double)(all.rows + 1);
    const double by = w < Trial::WAYS ? step : row;
    if (!w || w == Trial::WAYS) first = by;
    if (w < Trial::WAYS) {
      fprintf(stderr, "pluplu: way %u", g_trial.way[w].soon);
    } else {
      fprintf(stderr, "pluplu: open store of %u", g_trial.limit[w - Trial::WAYS]);
    }
    fprintf(stderr, ": %llu records, %.2fM rows, %.2fM steps, %.2f ns a step (+-%.2f), %.2f a row (+-%.2f), %.2f%% of the first\n",
            (unsigned long long)all.records, (double)all.rows * 1e-6, (double)all.steps * 1e-6, step, error(true), row, error(false),
            first > 0 ? 100 * by / first : 0);
  }
}

static void check_share(WorkerState& W) {
  auto run = [&](u32 t) {
    W.records++;
    W.record_sum += t;
    if (UNLIKELY(g_alone) && now_seconds() > g_alone_until) fetch_help();
    if (G.tasks[t].early && !g_both) return;
    if (UNLIKELY(!W.ready)) new_kernels(W);
    tell_record(W, t);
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
  u32 n = 0;
  for (u32 t; (t = next_record(mine)) != NONE;) {
    if (UNLIKELY(++n % 256 == 0) && !W.index) mind_large_pages();
    const bool trying = UNLIKELY(g_trial.n | g_trial.nlimits) && W.ready && W.F && !G.tasks[t].early && !g_both;
    if (UNLIKELY(trying)) trial_begins(W);
    look_ahead(t, G.ntasks);
    if (UNLIKELY(G.tasks[t].large) && !begin_large(t)) continue;
    run(t);
    if (UNLIKELY(trying)) trial_ends(W, t);
  }
}

static void worker(void* arg) {
  WorkerState& W = *(WorkerState*)arg;
  if (__atomic_exchange_n(&W.begun, true, __ATOMIC_ACQ_REL)) decline("a worker was started twice");
  const AtWork here(W);
  if (!W.index) g_times.went_on = now_seconds();
  meter::begin(W.index, meter::AFTERWARDS, meter::REST);
  check_share(W);
  const FastStats s = W.F ? W.F->totals() : FastStats();
  meter::checked(W.index, {s.steps, s.decls, s.rows, s.resets, s.open_resets - s.resets, now_seconds(), W.F && W.F->wide});
  meter::end();
}

static void print_totals(WorkerState* ws, int n) {
  static const char* kn[8] = {"axiom", "def", "thm", "opaque", "quot", "induct", "ctor", "block"};
  u64 kind_ns[8] = {}, kind_n[8] = {};
  WorkerState sum;
  FastStats f;
  int kernels = 0, wide = 0;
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
    if (!W.F) continue;
    f.add(W.F->totals());
    kernels++;
    wide += W.F->wide;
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
    if (wide) fprintf(stderr, "  %d of %d with AVX-512\n", wide, kernels);
    for (u32 i = 0; i < sum.nwhy; i++)
      fprintf(stderr, "  given up: %llu in %.2fs: %s\n", (unsigned long long)sum.why[i].n,
              (double)sum.why[i].ns * 1e-9, sum.why[i].why);
    f.print();
  }
  if (sum.slowest_task != NONE) {
    char* nm = name_to_string(G.decls[G.tasks[sum.slowest_task].first].name);
    fprintf(stderr, "slowest: %s %.3fs\n", nm, (double)sum.slowest_ns * 1e-9);
    xfree(nm);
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
static void all_done() {
  pthread_mutex_lock(&g_mutex);
  while (g_running) pthread_cond_wait(&g_change, &g_mutex);
  pthread_mutex_unlock(&g_mutex);
}

// The other workers.
struct Others { const pthread_attr_t* attr; WorkerState* ws; int threads; };
static Others g_others;
// Once, whoever asks and however often: a second thread for a worker would
// share that worker's kernels with the first.
static void start_others() {
  static std::atomic<bool> begun{false};
  if (begun.exchange(true)) return;
  for (int i = 1; i < g_others.threads; i++)
    if (!start_thread(g_others.attr, worker, &g_others.ws[i])) break;
}
// A record can ask more than once: the fast kernel when its first try is long,
// and the reference kernel each time its terms become many, which is once for
// each block of a record and once more when a record is begun again. Only the
// first worker asks, and only the first time counts.
static void fetch_help() {
  if (!g_alone) return;
  g_alone = false;
  if (work_left()) start_others();
}

// May this thread go as deep as a worker? It is the main thread, whose stack
// Linux lets grow up to a limit that the program may raise, as long as there is
// nothing below. Another thread would do too, and does elsewhere. But then
// threads have to be woken four times before the program ends, and on a machine
// that is shared with others this takes longer than to check a small file.
static bool deepen_stack() {
#if defined(__linux__) && !defined(PLU_SANITIZED)
#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000   // since Linux 4.17
#endif
  // What it may take anyway, which is free or in use already; and more for what
  // is on it now and for the gap that Linux leaves.
  const size_t USUAL = (size_t)8 << 20, MORE = (size_t)4 << 20, depth = g_stack_bytes + MORE;
  struct rlimit lim;
  if (getrlimit(RLIMIT_STACK, &lim) != 0 || lim.rlim_cur < USUAL || depth < 2 * USUAL) return false;
  if (lim.rlim_max != RLIM_INFINITY && lim.rlim_max < depth) return false;
  const uintptr_t here = (uintptr_t)__builtin_frame_address(0), page = 65536;
  if (here < 2 * depth) return false;
  char* const low = (char*)((here - depth) & ~(page - 1));
  const size_t room = (depth - USUAL) & ~(page - 1);
  void* const p = mmap(low, room, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE, -1, 0);
  if (p == MAP_FAILED) return false;
  munmap(p, room);
  if (p != low) return false;
  if (lim.rlim_cur != RLIM_INFINITY && lim.rlim_cur < depth) {
    lim.rlim_cur = depth;
    if (setrlimit(RLIMIT_STACK, &lim) != 0) return false;
  }
  return true;
#else
  return false;
#endif
}

// ---------------------------------------------------------------------------
// While the file is read.
//
// From a disk an export comes slower than eight processors can parse it. In the
// meantime the fast kernel checks records that are there. Of the declarations
// it finds those that the file has before the record and no others, as if they
// were replayed one after the other. The prelude may not be complete yet; then
// fewer operations are native, and the kernel unfolds the others. It mostly gives
// up where it would not have to, and once in a while gets to the end where the
// native operation gives up (0 ^ 2^70 = 0). Either way what it accepts is right,
// and stands, if in the end the file turns out to be one in good order, with each
// name there once, and with all its recursors. Whatever it does not accept has its
// turn later, as if nobody had looked at it, and so has all that is not for the
// fast kernel alone.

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
  nobody_at_work(g_early_ws, (int)g_early_threads);
  prelude_admit(g_verbose);
  g_early.store(EARLY_ON, std::memory_order_release);
  return true;
}

// An inductive block: the fast kernel types what its record states, and the
// reference kernel compares that with what it makes itself. Now it may stand on a
// wrong one, and then this may never end, or not within the memory there is.
static const u64 EARLY_FUEL = 1u << 20;
static const u32 EARLY_NODES = 1u << 20;

static bool early_block(WorkerState& W, u32 t) {
  if (W.F->check_block(t, true) != 3) return false;
  if (!W.K) new_ref_kernel(W);
  RK& K = *W.K;
  K.early = true;
  K.fuel = EARLY_FUEL;
  K.S.most = EARLY_NODES;
  bool good = false;
  const bool left = attempt(g_escape, [&] {
    try {
      K.check_task(t, 3);
      good = true;
    } catch (KernelError&) {
    } catch (OutOfFuel&) {
    }
  });
  K.S.most = RStore::ALL;
  K.fuel = ~0ull;
  K.early = false;
  return good && !left;
}

// False if the steps did not suffice.
static bool early_check(WorkerState& W, u32 t, u64 most_steps) {
  if (!W.F) {
    new_fast_kernel(W);
    W.usual_steps = W.F->step_limit;
  }
  Task& T = G.tasks[t];
  W.F->step_limit = W.usual_steps < most_steps ? W.usual_steps : most_steps;
  if (T.kind == TK_INDUCT) {
    T.early = early_block(W, t);
    W.early_blocks += T.early;
    return true;
  }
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
  const AtWork here(W);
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
  const bool trying = UNLIKELY(g_trial.n | g_trial.nlimits) && W.F;
  if (UNLIKELY(trying)) trial_begins(W);
  look_ahead(t, W.to);
  tell_record(W, t);
  if (G.tasks[t].kind != TK_INDUCT && !for_fast_kernel(t)) return true;
  if (rows_of(t) >= g_early_large || !early_check(W, t, EARLY_STEPS)) {
    put_off(t);
    return true;
  }
  if (UNLIKELY(trying)) trial_ends(W, t);
  W.early_n += G.tasks[t].early;
  W.early_left += !G.tasks[t].early;
  return true;
}

// The whole file is known now. Does what was accepted stand?
static void confirm_early(WorkerState* ws, int threads) {
  if (g_early.load() != EARLY_ON) return;
  const bool stands = g_ordered && !G.dup_names && !G.bare_blocks;
  const u32 *const was = (const u32*)&g_early_names, *const is = (const u32*)&WK;
  std::atomic<u32> dropped{0};
  in_parallel(threads, g_early_next.load(), 1u << 13, [&](u64 lo, u64 hi) {
    u32 n = 0;
    for (u32 t = (u32)lo; t < (u32)hi; t++) {
      Task& T = G.tasks[t];
      if (!T.early || (stands && (T.kind == TK_INDUCT || for_fast_kernel(t)))) continue;
      T.early = 0;
      n++;
    }
    dropped += n;
  });
  if (stands) {
    // A name that the kernel knows may have turned up only later.
    for (u32 i = 0; i < WKI_COUNT; i++)
      if (was[i] != is[i] && G.decl_of_name[is[i]] != NONE) forget_const_info(&G.decls[G.decl_of_name[is[i]]]);
  } else {
    forget_const_infos();
  }
  u64 n = 0, left = 0, blocks = 0;
  for (int i = 0; i < threads; i++) n += ws[i].early_n, left += ws[i].early_left, blocks += ws[i].early_blocks;
  g_times.early = n - dropped.load();
  if (g_verbose) {
    fprintf(stderr, "while reading: %llu records accepted, %llu given up; %u put off, %u of them not begun; %u have to be checked again; of the accepted ones %llu are blocks\n",
            (unsigned long long)n, (unsigned long long)left, g_nput_off.load(), g_nput_off.load() - g_next_put_off.load(), dropped.load(), (unsigned long long)blocks);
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
  const char* wrong = nullptr;   // with the file as a whole
};
static void first_thread(void* p) {
  First& F = *(First*)p;
  nobody_at_work(F.ws, F.threads);
  if (g_only_task == NONE && !quot_comes_out()) {
    F.wrong = "a quotient constant would not come out of Lean's kernel as the file states it";
    return;
  }
  supply_recursors(g_quot_init, g_verbose);
  CHECK(!G.decl_cap || G.ndecls <= G.decl_cap);   // see const_info
  // What does this export's prelude let the kernel compute natively? And could the
  // declarations be replayed one after the other? Settled first: definitions that
  // unfold into each other would keep a kernel busy for ever. In a large file
  // both at the same time.
  double t0 = now_seconds(), t1 = 0;
  auto look_at_order = [&](int threads) {
    g_ordered = file_order_is_replayable(threads);
    t1 = now_seconds();
  };
  if (F.threads > 1 && G.nnodes >= SMALL_FILE) {
    std::thread other(look_at_order, F.threads - 1);
    prelude_admit(g_verbose);
    other.join();
  } else {
    prelude_admit(g_verbose);
    t0 = now_seconds();
    look_at_order(F.threads);
  }
  const bool ordered = g_ordered;
  confirm_early(F.ws, F.threads);
  if (!ordered || getenv("PLU_SEARCH")) {
    F.searched = true;
    if (g_only_task == NONE && has_cycle()) {
      F.wrong = "declarations refer to each other in a circle";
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
  share_out((u32)F.threads, g_early_next.load());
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
  if (const char* f = getenv("PLU_SOON")) g_way.soon = (u32)strtoul(f, nullptr, 10);
  if (const char* f = getenv("PLU_TRIAL"))
    if (!g_trial.n && !g_trial.read(f)) decline("PLU_TRIAL: WEIGHT*SOON/WEIGHT*SOON..");
  if (const char* f = getenv("PLU_TRIAL_OPEN"))
    if (!g_trial.nlimits && !g_trial.read_limits(f)) decline("PLU_TRIAL_OPEN: UNITS,UNITS,.. the largest first");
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

void kernel_stores(std::vector<Range>& all) {
  for (int i = 0; i < g_others.threads; i++)
    if (const FastKernel* const F = g_others.ws[i].F) F->stores(all);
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
  g_others = Others{&attr, ws, threads};
  const bool small = G.nnodes < ALONE_ROWS && !g_both && !getenv("PLU_PARTS");   // testing: all begin at once
  g_alone = small && threads > 1;
  g_alone_until = now_seconds() + ALONE_SECONDS;
  if (small && deepen_stack()) {
    set_stack_limit(g_stack_bytes);
    first_thread(&F);
  } else {
    if (!start_thread(&attr, first_thread, &F)) decline("cannot start a thread");
    pthread_mutex_lock(&g_mutex);
    while (g_running && !F.ready) pthread_cond_wait(&g_change, &g_mutex);
    pthread_mutex_unlock(&g_mutex);
  }
  if (F.wrong) {
    if (g_verbose) fprintf(stderr, "rejected: %s\n", F.wrong);
    return EXIT_REJECT;
  }
  if (!small) start_others();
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
  if (g_trial.n | g_trial.nlimits) tell_trial(ws, threads);
  if (forward && !F.searched && g_only_task == NONE) {
    // The order of the file said this could not be.
    if (g_verbose) fprintf(stderr, "a lookup reached forward in an ordered file\n");
    if (has_cycle()) return EXIT_REJECT;
  }
  if (g_both) return report_both(&attr);
  if (g_declined.load()) return EXIT_DECLINE;
  return EXIT_ACCEPT;
}
