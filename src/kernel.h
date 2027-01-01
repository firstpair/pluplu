// The fast kernel (fast.h) as the rest of the checker sees it, and what does
// not depend on the processor that it is compiled for.
#pragma once
#include "store.h"
#include <vector>

// What a constant's declaration tells about its applications (fast_info.cpp).
static const u32 CI_ARGS = 48;                        // bit i below: argument i need not be the same in two
static const u64 CI_SKIP = (1ull << CI_ARGS) - 1;     // applications for them to be equal, given that there
static const u32 CI_ARITY_SHIFT = 48;                 // are as many as the seven bits from here say
static const u64 CI_PROOF = 1ull << 56;               // applications are proofs
static const u64 CI_DATA = 1ull << 57;                // applications are no proofs
static const u64 CI_PROP = 1ull << 58;                // applications that are types are propositions
static const u64 CI_TYPE = 1ull << 59;                // applications that are types are no propositions
static const u64 CI_NATIVE = 1ull << 60;              // without universe levels it may be a native function
static const u64 CI_KNOWN = 1ull << 63;
u64 const_info(const Decl* d);
void fetch_const_info(u32 decl);   // it will be asked for
void forget_const_info(const Decl* d);   // since what the kernel knows by name has changed
void forget_const_infos();               // since the declarations are others
// The same of a type as the file wrote it: 1 if it is a proposition, 0 if not, 2 if that does not show.
int row_is_prop(u32 row);
bool may_be_native(u32 name);

// What only `-v` shows and what would be counted all the time is counted in
// builds with PLU_COUNT.
#ifdef PLU_COUNT
#define PLU_TRACE
#define COUNT(what) ((void)(what)++)
// How many declarations took 2^k steps, and how many steps these took in all.
extern std::atomic<u64> g_by_steps[2][64];
FORCE_INLINE void tell_steps(u64 steps) {
  const int k = 63 - __builtin_clzll(steps | 1);
  g_by_steps[0][k]++;
  g_by_steps[1][k] += steps;
}
#else
#define COUNT(what) ((void)0)
FORCE_INLINE void tell_steps(u64) {}
#endif

// PLU_TRACE: for a program that follows the loads and stores of one thread: where the tables
// lie, and which record is being checked (check.cpp).
#ifdef PLU_TRACE
FORCE_INLINE void tell_area(const char* name, const void* p, size_t bytes) {
  fprintf(stderr, "area %s %llx %llx\n", name, (unsigned long long)(uintptr_t)p, (unsigned long long)((uintptr_t)p + bytes));
}
#else
FORCE_INLINE void tell_area(const char*, const void*, size_t) {}
#endif

// What a row is evaluated for.
enum Purpose : u8 { FOR_OTHER, FOR_ARG, FOR_DOMAIN, FOR_RESULT, FOR_BINDER, FOR_LET, FOR_INFER, FOR_DECL, FOR_BODY, FOR_RULE,
                    FOR_FIELD, FOR_OPEN, FOR_SIDES, PURPOSES };
#ifdef PLU_COUNT
struct Purposes {
  u8 now = FOR_OTHER;
  u32 in_proof = 0;           // the arguments under way that are proofs
  u64 evals[PURPOSES] = {}, old[PURPOSES] = {}, proofs[PURPOSES + 1] = {}, args[PURPOSES] = {};   // proofs: the last for what is in none
  // For a jump out of evaluations under way, which skips what For does at its end.
  struct State { u8 now; u32 in_proof; };
  State state() const { return State{now, in_proof}; }
  void back_to(State s) { now = s.now, in_proof = s.in_proof; }
  void add(const Purposes& o) {
    for (u32 i = 0; i < PURPOSES; i++) {
      evals[i] += o.evals[i];
      old[i] += o.old[i];
      proofs[i] += o.proofs[i];
      args[i] += o.args[i];
    }
  }
};
struct For {
  Purposes& p;
  const u8 before;
  const bool proof;
  For(Purposes& p, u8 what) : p(p), before(p.now), proof(false) { p.now = what; }
  For(Purposes& p, bool is_proof) : p(p), before(p.now), proof(is_proof) {
    p.in_proof += proof;
    p.args[p.now] += proof && p.in_proof == 1;
  }
  ~For() {
    p.now = before;
    p.in_proof -= proof;
  }
};
u64 proof_binders(const Decl* d);   // bit i: the type of argument i is a proposition, as far as that shows
#define AS(what, ...) ([&] { const For for_(st.why, what); return __VA_ARGS__; }())
#define COUNTING(...) __VA_ARGS__
#else
#define AS(what, ...) (__VA_ARGS__)
#define COUNTING(...)
#endif

struct FastStats {
#ifdef PLU_COUNT
  Purposes why;
#endif
  u64 decls = 0, accepted = 0, fallbacks = 0, resets = 0, open_resets = 0;
  u64 values = 0, opens = 0, units = 0, evals = 0, types = 0, checks = 0, hits = 0, steps = 0;
  u64 rows = 0;               // of the declarations
  u64 probes = 0, probes_out = 0, probe_lost = 0, thrown = 0, waited = 0;
  void add(const FastStats& o) {
#ifdef PLU_COUNT
    why.add(o.why);
#endif
    decls += o.decls;
    accepted += o.accepted;
    fallbacks += o.fallbacks;
    resets += o.resets;
    open_resets += o.open_resets;
    values += o.values;
    opens += o.opens;
    units += o.units;
    evals += o.evals;
    types += o.types;
    checks += o.checks;
    hits += o.hits;
    steps += o.steps;
    rows += o.rows;
    probes += o.probes;
    probes_out += o.probes_out;
    probe_lost += o.probe_lost;
    thrown += o.thrown;
    waited += o.waited;
  }
  void print() const;
};

struct FastKernel {
  int format = 32;
  bool wide = false;          // the one for processors with AVX-512
  bool quot_init = false;
  u32 hidden_at = 0;          // the declarations of a block that are not there yet (check_block)
  u32 hidden_n = 0;
  u64 steps = 0;              // work done on this declaration
  u64 step_limit = 0;         // give up beyond this
  u64 first_try = ~0ull;      // and beyond this, which changes nothing before
  const char* why = nullptr;  // it gave up
  u32 soon = 64;              // so many units before it is written, new memory is asked for
  // Sizes of the store of open values that one run tries, by turns that are drawn each
  // time when it is emptied: in units of 8 bytes, the largest one first (Trial in check.cpp).
  static const u32 LIMITS = 4;
  u32 limit[LIMITS] = {}, nlimits = 0;
  u32 limit_now = 0, limit_before = 0, emptied = 0;
  u64 limit_lot = 0, emptying = 0;   // nanoseconds, for the trial to take

  virtual void init() = 0;
  // As if it were new: on another thread, and after what is known of the export
  // as a whole has changed.
  virtual void start_over() = 0;
  // True: the declaration is accepted. False: not decided here. Of a type, a
  // constructor or a recursor only that the type it states is well typed.
  virtual bool check_decl(const Decl* d) = 0;
  // Types what the file states for an inductive block, in three steps: its
  // types, its constructors, its recursors. Returns how many of them went well.
  virtual u32 check_block(u32 task, bool early = false) = 0;
  virtual FastStats totals() const = 0;
  // Its largest arrays, when it is not needed any more.
  virtual void stores(std::vector<Range>& all) const = 0;

 protected:
  ~FastKernel() = default;    // a worker keeps its kernel to the end
};
// One for this thread on this processor.
FastKernel* make_fast_kernel(u32 thread);
// The one for processors with AVX-512; null if the thread is not to have it.
FastKernel* make_wide_kernel(u32 thread);
