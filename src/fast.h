// The fast kernel: an evaluator over hash-consed values.
//
// It checks definitions, theorems, opaque constants and axioms, and it can
// only say "accepted". Whatever it cannot accept, for any reason, goes to the
// reference kernel, which alone decides rejections. It takes every safe
// declaration of the file for given but the one it checks; that this is not
// circular is settled before it starts (order.h).
//
// A value is a term of the export with the values of its bound variables put
// in: evaluation builds, it never reduces. Applications are flat (a head and
// a run of arguments), functions are closures over the export's own rows, and
// every value is interned, so equal values have equal ids and what is known
// about a value (its type, its weak head normal forms, its unfolding) sits in
// an array beside it. A worker keeps its values over many declarations.
//
// An opened binder is a local named by its type and by how many binders of
// that same type were open before it. So the same term under the same types
// is the same value wherever it is met, and what was found out about it
// holds there too: a fact about a value depends on nothing but the value.
#pragma once
#include "level.h"
#include "wk.h"
#include "prelude.h"
#include "probe.h"

typedef u32 V;      // a value; 0 is none
typedef u32 Env;    // an environment row; 0 is none

enum : u32 {
  V_NONE = 0,
  V_PH,       // the placeholder: fills a slot that nothing reads
  V_SORT,     // a = level
  V_CONST,    // a = name, b = level list, c = declaration + 1 or 0
  V_APP,      // a = head (never an application), b = first argument in the pool, c = count
  V_LAM,      // a = domain, b = body row, c = environment
  V_PI,       // same
  V_PILAM,    // the type of the function (a, b, c): for x, the type of the body at x
  V_PROJ,     // a = structure name, b = field, c = structure
  V_NAT,      // (a, b) = value below 2^64; VF_BIG: a = index of a big number
  V_STR,      // a = index of the literal
  V_BYTES,    // a = index of the literal
  V_LOCAL,    // a = how many binders of this type were open, b = type
  V_LET,      // a = type, b = value, c = body with the value put in
};
static const u32 VF_OPEN = 1u << 4;   // mentions a local
static const u32 VF_BIG = 1u << 5;

static const V PH = 1;                // the placeholder's id
static const u32 TY_CHECKED = 1u << 31;

struct VNode {
  u32 w, a, b, c;
};

// What is known about a value. 0 is "not known" throughout.
struct VMemo {
  u32 ty;      // its type; TY_CHECKED: and the value has been type checked
  u32 core;    // weak head normal form without unfolding
  u32 corec;   // the same, structures of projections reduced without unfolding
  u32 whnf;
  u32 unf;     // 1: does not unfold; else what it unfolds to

  // Only for V_PILAM. It is already in weak head normal form, so
  // whnf_core never reads or writes its core slot.
  V& closed_codomain() { return core; }
};

struct EnvRow {
  u32 val;
  u32 parent;  // 0 at a root
  u32 sub;     // the universe substitution in force
  u32 depth;   // bit 31: some value in the chain mentions a local
};

// Thrown when the fast kernel gives a declaration up.
struct Fallback {
  const char* why;
};
[[noreturn]] NOINLINE void fast_fail(const char* why);

// Open-addressing set of ids with their hashes; id 0 is "empty".
struct HTab {
  struct Slot { u32 h; u32 id; };
  Slot* t = nullptr;
  u32 mask = 0;
  u32 count = 0;
  u32 base_cap = 0;
  void init(u32 cap_pow2);
  void clear();     // back to the first size when it has grown much
  NOINLINE void grow();
  FORCE_INLINE void added() {
    if (UNLIKELY((u64)(++count) * 2 > (u64)mask)) grow();
  }
};

// Thrown by tick() when a reduction has gone on far beyond its budget. Unwinding
// is dear, so a comparison whose budget is used up does not throw: it answers
// "not equal", and whoever set the budget knows better than to believe it.
struct ProbeOut {};

struct FastStats {
  u64 decls = 0, accepted = 0, fallbacks = 0, resets = 0;
  u64 values = 0, envs = 0, evals = 0, eval_hits = 0, steps = 0;
  u64 probes = 0, probes_out = 0, probe_lost = 0, thrown = 0, waited = 0;
  void add(const FastStats& o) {
    decls += o.decls;
    accepted += o.accepted;
    fallbacks += o.fallbacks;
    resets += o.resets;
    values += o.values;
    envs += o.envs;
    evals += o.evals;
    eval_hits += o.eval_hits;
    steps += o.steps;
    probes += o.probes;
    probes_out += o.probes_out;
    probe_lost += o.probe_lost;
    thrown += o.thrown;
    waited += o.waited;
  }
  void print() const;
};

enum : int { Q_FALSE = 0, Q_TRUE = 1, Q_UNDEF = 2 };

struct FK {
  int format = 32;
  bool quot_init = false;

  // ---- values
  Vec<VNode> N;
  Vec<VMemo> M;
  Vec<u32> A;                 // arguments of applications
  HTab vt;
  // ---- environments
  Vec<EnvRow> E;
  HTab et;
  // ---- universe levels
  Arena arena{(size_t)1 << 18};
  Names names;
  Levels L;
  Vec<u32> LP;                // level lists: LP[off] = n, then n levels
  HTab lt;
  struct Sub { const u32* names; u32 n; u32 list; Env root; };
  Vec<Sub> subs;              // subs[0]: no parameters
  HTab subt;
  Vec<Lv> canon;              // the parameters every declaration's own are renamed to
  struct LvSlot { u32 gid, sub, lv, used; };
  LvSlot* lvc = nullptr;      // (export level, substitution) -> level
  // ---- literals
  Vec<const BN*> bigs;
  Vec<const Str*> strs;
  // ---- evaluation cache: (row, environment) -> value
  struct EvSlot { u32 row, env, val; };
  EvSlot* evc = nullptr;
  u32 evmask = 0;
  // ---- conversion
  GenMap eq_yes;              // pairs found equal: kept for the session
  GenMap eq_no;               // same-head pairs whose arguments differ: per declaration
  GenMap eq_out;              // ... whose comparison ran out, and the budget it had: likewise
  GenMap unit_like;
  GenMap c_major;             // recursor name -> inductive type of its major premise
  bool eager_reduce = false;
  // ---- open binders
  Vec<V> open_ty;             // the types of the locals in scope
  GenMap lcount;              // type -> how many locals of it are open
  // ---- scratch
  Vec<u32> stk;               // values and rows, used as a stack
  V wkv[WKI_COUNT];           // constants without levels, made once a session
  u64 steps = 0;              // work done on this declaration: rule steps and evaluations
  u64 step_limit = 0;         // give up beyond this
  u64 step_stop = 0;          // where the comparison in progress stops, as far as it is a guess
  u64 step_hard = 0;          // where a reduction is broken off: step_limit unless on a budget
  bool probing = false;
  bool cut = false;           // the guess in progress is known to need more than it has
  ProbeBudget probe;
  u32 value_limit = 0;        // a session ends at a declaration boundary past this many values
  u32 value_cap = 0;          // a declaration that needs more is given up
  const char* why = nullptr;
  FastStats st;

  void init();
  void reset_session();
  FastStats totals() const {
    FastStats t = st;
    t.values += N.n;
    t.envs += E.n;
    return t;
  }
  // True: the declaration is accepted. False: not decided here.
  bool check_decl(const Decl* d);

  // ---- store (fast_eval.cpp)
  FORCE_INLINE u32 tag(V v) const { return N[v].w & 15u; }
  FORCE_INLINE bool is_open(V v) const { return N[v].w & VF_OPEN; }
  FORCE_INLINE bool is_const(V v, u32 name) const { return tag(v) == V_CONST && N[v].a == name; }
  FORCE_INLINE bool is_const0(V v, u32 name) const {   // without universe levels
    return tag(v) == V_CONST && N[v].a == name && N[v].b == 0;
  }
  FORCE_INLINE bool is_pi(V v) const { u32 t = tag(v); return t == V_PI || t == V_PILAM; }
  FORCE_INLINE V head(V v) const { return tag(v) == V_APP ? N[v].a : v; }
  FORCE_INLINE u32 nargs(V v) const { return tag(v) == V_APP ? N[v].c : 0; }
  FORCE_INLINE V arg(V v, u32 i) const { return A[N[v].b + i]; }
  FORCE_INLINE const u32* lvls(V c) const { return LP.d + N[c].b; }   // [n, l1..ln]
  FORCE_INLINE const Decl* decl_of(V c) const {
    u32 di = N[c].c;
    return di ? &G.decls[di - 1] : nullptr;
  }

  V intern(u32 w, u32 a, u32 b, u32 c);
  V mk_sort(Lv l) { return intern(V_SORT, l, 0, 0); }
  V mk_const(u32 name, u32 list);
  V mk_app(V h, const V* as, u32 n);       // as may point into the pool
  V mk_app1(V h, V a) { return mk_app(h, &a, 1); }
  V mk_binder(u32 t, V dom, u32 body, Env env) {
    return intern(t | ((N[dom].w | env_open(env)) & VF_OPEN), dom, body, env);
  }
  V mk_proj(u32 sname, u32 idx, V s) { return intern(V_PROJ | (N[s].w & VF_OPEN), sname, idx, s); }
  V mk_let(V t, V v, V b) { return intern(V_LET | ((N[t].w | N[v].w | N[b].w) & VF_OPEN), t, v, b); }
  V mk_local(u32 k, V ty) { return intern(V_LOCAL | VF_OPEN, k, ty, 0); }
  V mk_nat(u64 v) { return intern(V_NAT, (u32)v, (u32)(v >> 32), 0); }
  V mk_nat_bn(const BN* b);                // b must outlive the session
  V mk_lit(u32 t, const Str* s);
  bool nat_small(V v) const { return !(N[v].w & VF_BIG); }
  u64 nat_u64(V v) const { return (u64)N[v].a | ((u64)N[v].b << 32); }
  const BN* nat_bn(V v);                   // as a big number, in the arena when small
  const Str* lit(V v) const { return strs[N[v].a]; }
  V wk(u32 which, u32 name) {
    if (UNLIKELY(!wkv[which])) wkv[which] = mk_const(name, 0);
    return wkv[which];
  }

  u32 mk_levels(const Lv* ls, u32 n);
  u32 mk_sub(const u32* pnames, u32 n, u32 list);
  Lv lvl(u32 gid, u32 sub);
  u32 lvl_list(const u32* gl, u32 sub);

  FORCE_INLINE u32 env_open(Env e) const { return (E[e].depth >> 31) << 4; }   // VF_OPEN or 0
  Env push(Env e, V v);
  V lookup(Env e, u32 i);
  Env trim(Env e, u32 body_row);
  FORCE_INLINE Env root_for(u32 row_w, Env e) { return (row_w & F_LPARAM) ? subs[E[e].sub].root : subs[0].root; }
  FORCE_INLINE static bool reads0(u32 row) { return node_sup(G.nodes[row].w) & 1u; }

  V eval(u32 row, Env env);
  V eval_miss(u32 row, Env env);
  // What a binder value gives for x: a function's body, a function type's
  // codomain, or for the type of a function the type of its body.
  V inst(V binder, V x);
  // Bind the arguments src[off..off+n) to the functions that `row` is,
  // one inside the other, for as many as there are; *used says how many.
  V apply_row(u32 row, Env env, const Vec<u32>& src, u32 off, u32 n, u32* used);

  // ---- reduction (fast_whnf.cpp)
  const Decl* find(u32 name) {
    if (name >= G.nnames) return nullptr;
    u32 di = G.decl_of_name[name];
    if (di == NONE) return nullptr;
    const Decl* d = &G.decls[di];
    return d->safety == SAFE ? d : nullptr;
  }
  const Decl* get(u32 name) {
    const Decl* d = find(name);
    if (UNLIKELY(!d)) fast_fail("unknown constant");
    return d;
  }
  FORCE_INLINE void tick() {
    if (UNLIKELY(++steps > step_hard)) out_of_steps();
  }
  // The guess in progress has used up its budget: "not equal" means nothing now.
  FORCE_INLINE bool spent() const { return UNLIKELY(steps > step_stop); }
  [[noreturn]] NOINLINE void out_of_steps();
  V whnf_core(V v, bool cheap_proj = false);
  V whnf_core_miss(V v, bool cheap_proj);
  V whnf(V v);
  V whnf_miss(V v);
  const Decl* is_delta(V v);
  bool unfold(V v, V* out);                // delta, and beta with the arguments at hand
  V beta(V v);                             // v is an application of a function value
  bool reduce_rec(V v, bool cheap_proj, V* out);
  bool quot_reduce(V v, V* out);
  bool ind_reduce(V v, bool cheap_proj, V* out);
  u32 major_induct(const Decl* rec);
  V to_ctor_when_K(const Decl* induct, u32 nparams, V e);
  V to_ctor_when_structure(const Decl* induct, const Decl* rec, V e);
  bool reduce_proj_core(V c, u32 sname, u32 idx, V* out);
  bool is_nat_op(V v) const;               // a native function of numbers with all its arguments
  bool reduce_nat(V v, V* out);
  bool is_nat_lit_ext(V v) { return tag(v) == V_NAT || is_const0(v, WK.Nat_zero); }
  V nat_lit_to_ctor(V v);
  V string_lit_to_ctor(V v);
  V byte_array_lit_data(V v);

  // ---- typing (fast_tc.cpp)
  FORCE_INLINE V infer(V v, bool checked) {
    u32 m = M[v].ty;
    if (LIKELY(m && (!checked || (m & TY_CHECKED)))) return m & ~TY_CHECKED;
    return infer_miss(v, checked);
  }
  V infer_miss(V v, bool checked);
  V infer_app(V v, bool checked);
  V infer_proj(V v, bool checked);
  V infer_lit(V v);
  V const_type(V c);
  bool pi_reads(V pi) const { return reads0(N[pi].b); }
  V ensure_sort(V t);
  V ensure_pi(V t);
  bool is_prop(V type);                    // the type is a proposition
  V open_local(V dom);
  void close_local();

  // ---- conversion (fast_tc.cpp)
  bool def_eq(V a, V b);
  bool def_eq_core(V a, V b);
  int quick(V a, V b);
  bool def_eq_binding(V a, V b);
  bool def_eq_levels(u32 list1, u32 list2);
  bool def_eq_args(V a, V b);
  // The same function with as many arguments on both sides (its universe
  // levels, or the structure it is projected from, may still differ).
  bool same_call(V a, V b) const;
  bool may_reduce(V head) const;           // a call of it may be more than its head and arguments
  bool def_eq_heads(V f, V g);             // of a same_call
  bool def_eq_call(V a, V b);              // equal heads and arguments, for a same_call
  bool guess_args(V a, V b);               // the arguments, in a guess that remembers which were too much
  int probe_call(V a, V b);                // ... on a budget: 1, 0, or -1 for "cannot say"
  template <class F> int guess(u64 key, F&& f);
  bool def_eq_app(V a, V b);
  int proof_irrel(V a, V b);
  int def_eq_offset(V a, V b);
  int lazy_delta(V& a, V& b);
  enum Status { ST_CONTINUE, ST_UNKNOWN, ST_EQUAL, ST_DIFF };
  bool can_step(V v);                      // unfolds, or is a projection that may reduce
  V step(V v);                             // one unfolding, and what follows from it
  int step_on_budget(V v, V* out);
  Status lazy_delta_step(V& a, V& b);
  bool lazy_delta_proj(V a, V b, u32 sname, u32 idx);
  bool try_unfold_proj_app(V e, V* out);
  bool try_eta(V a, V b);
  bool try_eta_rec(V t, V s, int* res);
  bool try_eta_struct(V a, V b);
  int try_string_lit(V t, V s);
  bool is_unit_like(V t);
  bool is_unit_like_core(V t);
  bool def_eq_unit_like(V a, V b);
  bool is_nat_zero(V v) {
    return is_const0(v, WK.Nat_zero) || (tag(v) == V_NAT && nat_small(v) && nat_u64(v) == 0);
  }
  bool is_nat_succ(V v, V* pred);
};
