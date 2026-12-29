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
#define COUNT(what) ((void)(what)++)
#else
#define COUNT(what) ((void)0)
#endif

struct FastStats {
  u64 decls = 0, accepted = 0, fallbacks = 0, resets = 0, open_resets = 0;
  u64 values = 0, opens = 0, units = 0, evals = 0, types = 0, checks = 0, hits = 0, steps = 0;
  u64 probes = 0, probes_out = 0, probe_lost = 0, thrown = 0, waited = 0;
  void add(const FastStats& o) {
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
