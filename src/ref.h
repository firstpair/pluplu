// The reference kernel: Lean 4.38's type checker, rule by rule, on a
// worker-local store of hash-consed terms. It decides every rejection and
// checks inductive types, quotients and anything the fast kernel hands over.
//
// Terms here are Lean's own: binary applications, de Bruijn indices, free
// variables for opened binders, substitution by copying. Equal ids mean equal
// terms in the sense of Lean's `==` (binder names and annotations ignored),
// except in "names matter" mode, which nested inductive types need.
#pragma once
#include "level.h"
#include "wk.h"

typedef u32 E;   // a term of the worker's store

struct FVarDecl {
  E type;
  E value;        // NONE unless the variable stands for a let
  u32 name_info;  // binder name | binder info << 30
  u32 run = 0;    // the last time that it became a bound variable (RStore::mark_bound),
  u32 at = 0;     // and at which place then
};

struct Lit {
  u32 kind;       // T_NAT, T_STR or T_BYTES
  u32 pad;
  const void* p;  // BN* or Str*
  u64 h;
};

// Thrown to restart an inductive block with binder names kept apart.
struct NeedNames {};

// Thrown when a computation that was given a step budget has used it up.
struct OutOfFuel {};
[[noreturn]] NOINLINE void out_of_fuel();

// Before the prelude and the order checks, while the store has one owner.
void supply_recursors(bool quot_init, bool verbose);

struct RStore {
  Arena arena{(size_t)1 << 18};
  Names names;
  Levels lv;
  Vec<Node> n;
  Vec<E> first_app;        // first application with this id as its newer child, or zero
  IdTable cons;
  // "names matter" mode: binder names and annotations are part of a term's
  // identity, and cls[e] names the class of terms equal to e up to them.
  bool names_matter = false;
  Vec<u32> cls;
  Vec<u32> let_name;
  IdTable cons_cls;
  // level lists of constants: lpool[off] = n, then n levels
  Vec<u32> lpool;
  IdTable lcons;
  Vec<Lit> lits;
  IdTable litcons;
  Vec<FVarDecl> fvars;
  GenMap imp;                      // export row id -> term
  GenMap memo_inst, memo_lift, memo_lower, memo_abs, memo_lp, memo_has;
  // the substitution in progress
  const E* sub = nullptr;
  u32 sub_n = 0, sub_start = 0;
  bool sub_rev = false;
  u32 shift_start = 0, shift_d = 0;
  u32 abs_run = 0;
  u32 abs_n = 0;
  u32 has_idx = 0;

  // Called when a record turns out to need many terms.
  static const u32 MANY = 1u << 13;
  static const u32 ALL = 0x0FFFFFF0u;   // no store can hold more
  u32 most = ALL;                       // OutOfFuel beyond so many, if they are fewer
  void (*when_long)() = nullptr;

  void init();
  // Forget everything: a new task starts.
  void reset(bool keep_names_apart);

  // ---- reading terms
  // The checking build looks at each number first: is it one of a term, and of the
  // kind that the use supposes?
  FORCE_INLINE u32 word(E e) const {
    DCHECK(e < n.n);
    return n[e].w;
  }
  FORCE_INLINE u32 tag(E e) const { return word(e) & 15u; }
  FORCE_INLINE u32 lbr(E e) const { return word(e) >> LBR_SHIFT; }
  FORCE_INLINE bool has_loose_bvars(E e) const { return lbr(e) != 0; }
  FORCE_INLINE bool has_lparam(E e) const { return word(e) & F_LPARAM; }
  FORCE_INLINE bool has_fvar(E e) const { return word(e) & F_FVAR; }
  FORCE_INLINE const Node& of(E e, [[maybe_unused]] u32 t) const {
    DCHECK(tag(e) == t);
    return n[e];
  }
  FORCE_INLINE const Node& of_binder(E e) const {
    DCHECK(tag(e) == T_LAM || tag(e) == T_PI);
    return n[e];
  }
  // The key under which Lean's own tables would file e.
  FORCE_INLINE u32 key(E e) const { return names_matter ? cls[e] : e; }
  FORCE_INLINE bool eq(E a, E b) const { return a == b || (names_matter && cls[a] == cls[b]); }
  FORCE_INLINE bool is_app(E e) const { return tag(e) == T_APP; }
  FORCE_INLINE E app_fn(E e) const { return of(e, T_APP).a; }
  FORCE_INLINE E app_arg(E e) const { return of(e, T_APP).b; }
  FORCE_INLINE E bind_dom(E e) const { return of_binder(e).a; }
  FORCE_INLINE E bind_body(E e) const { return of_binder(e).b; }
  FORCE_INLINE u32 bind_ni(E e) const { return of_binder(e).c; }
  FORCE_INLINE u32 const_name(E e) const { return of(e, T_CONST).a; }
  FORCE_INLINE const u32* const_lvls(E e) const { return lpool.d + of(e, T_CONST).b; }   // [n, l1..ln]
  FORCE_INLINE Lv sort_level(E e) const { return of(e, T_SORT).a; }
  FORCE_INLINE bool is_const(E e, u32 name) const { return tag(e) == T_CONST && n[e].a == name; }
  FORCE_INLINE bool is_const0(E e, u32 name) const { return is_const(e, name) && const_lvls(e)[0] == 0; }   // without universe levels
  E get_app_fn(E e) const {
    while (tag(e) == T_APP) e = n[e].a;
    return e;
  }
  u32 get_app_num_args(E e) const {
    u32 k = 0;
    while (tag(e) == T_APP) { e = n[e].a; k++; }
    return k;
  }
  // Appends the arguments in application order; returns the head.
  E get_app_args(E e, Vec<E>& args) const;
  // Appends the arguments last first; returns the head.
  E get_app_rev_args(E e, Vec<E>& args) const;
  // Literals
  bool is_nat_lit(E e) const { return tag(e) == T_NAT; }
  bool nat_is_small(E e) const { return !(of(e, T_NAT).w & F_X); }
  u64 nat_small(E e) const {
    DCHECK(nat_is_small(e));
    return (u64)n[e].a | ((u64)n[e].b << 32);
  }
  const BN* nat_big(E e) const {
    DCHECK(!nat_is_small(e));
    return (const BN*)lits[n[e].a].p;
  }
  // The literal as a big number (allocated in `a` when small).
  const BN* nat_value(E e, Arena& a) const;
  const Str* str_value(E e) const {
    DCHECK(tag(e) == T_STR || tag(e) == T_BYTES);
    return (const Str*)lits[n[e].a].p;
  }

  // ---- making terms
  E mk_bvar(u32 i);
  E mk_sort(Lv l);
  E mk_const(u32 name, const Lv* ls, u32 nls);
  E mk_app(E f, E a);
  E mk_app_n(E f, const E* args, u32 k);
  E mk_rev_app(E f, const E* rev_args, u32 k);
  E mk_binder(u32 t, u32 name_info, E dom, E body);
  E mk_lam(u32 name_info, E dom, E body) { return mk_binder(T_LAM, name_info, dom, body); }
  E mk_pi(u32 name_info, E dom, E body) { return mk_binder(T_PI, name_info, dom, body); }
  E mk_let(u32 name, E type, E val, E body, bool nondep);
  E mk_proj(u32 sname, u32 idx, E e);
  E mk_nat_u64(u64 v);
  E mk_nat(const BN* b);   // b must outlive the task (arena or export)
  E mk_str(const Str* s);
  E mk_bytes(const Str* s);
  E mk_mdata(E e);
  E mk_fvar(u32 id);
  // A new free variable with a declaration, as local_ctx::mk_local_decl.
  E new_local(u32 name_info, E type, E value = NONE);
  FORCE_INLINE const FVarDecl& local(E fvar) const { return fvars[n[fvar].a]; }

  // ---- operations of the kernel
  // bvar (start + i) := subst[i], or subst[k - i - 1] when rev; later variables move down by k.
  E instantiate_core(E e, u32 start, const E* subst, u32 k, bool rev);
  E instantiate(E e, const E* subst, u32 k) { return instantiate_core(e, 0, subst, k, false); }
  E instantiate1(E e, E s) { return instantiate_core(e, 0, &s, 1, false); }
  E instantiate_rev(E e, const E* subst, u32 k) { return instantiate_core(e, 0, subst, k, true); }
  E lift_loose_bvars(E e, u32 start, u32 d);
  E lower_loose_bvars(E e, u32 start, u32 d);
  bool has_loose_bvar(E e, u32 idx);
  E abstract(E e, const E* fv, u32 k);
  // local_ctx::mk_pi / mk_lambda
  E mk_binding(bool is_lambda, const E* fv, u32 k, E body, bool remove_dead_let = false);
  // Many terms that begin with the same binders: what the types of those are,
  // each under the ones before it, is worked out once.
  struct Binders { Vec<E> fv, types; };
  void share_binders(Binders& b);           // from b.fv, which are no lets
  E mk_binding(bool is_lambda, Binders& b, const E* fv, u32 k, E body);   // b's, then these
  E instantiate_lparams(E e, const u32* ps, const Lv* ls, u32 k, bool rows = true);
  // e with these children instead of its own; e itself when they are the same.
  E update(E e, u32 a, u32 b, u32 c) {
    Node x = n[e];
    return rebuild(e, x, a, b, c);
  }
  // cheap_beta_reduce
  E cheap_beta_reduce(E e);
  E import(u32 gid);

 private:
  E add_node(u32 where, Node x, u32 let);
  void set_class(E id);
  E intern(u32 w, u32 a, u32 b, u32 c, u32 d);
  u64 node_hash(u32 w, u32 a, u32 b, u32 c, u32 d) const;
  u64 cls_hash(u32 id) const;
  u32 intern_levels(const Lv* ls, u32 k);
  u32 intern_lit(u32 kind, const void* p);
  E inst_rec(E e, u32 offset);
  E inst_open(E e, u32 offset);
  E lift_rec(E e, u32 offset);
  E lower_rec(E e, u32 offset);
  E abs_rec(E e, u32 offset);
  void mark_bound(const E* fv, u32 k);
  E under_binders(E e, u32 k);
  E lp_rec(E e);
  bool has_rec(E e, u32 offset);
  E rebuild(E e, const Node& x, u32 a, u32 b, u32 c);
};

// ---------------------------------------------------------------------------
// The kernel.

// A constant made by the kernel itself (types, constructors and recursors of
// the block being checked): its type, value and rule bodies are terms of the
// worker's store, not rows of the export.
static const u32 LOCAL_TASK = 0xFFFFFFFEu;

struct Overlay {
  Vec<const Decl*> ds;
  GenMap by_name;     // name -> index into ds, plus 1
  void clear() { ds.clear(); by_name.clear(); }
  void add(const Decl* d) {   // as Lean's add_core: a later entry replaces an earlier one
    ds.push(d);
    by_name.put(d->name, ds.n);
  }
  const Decl* find(u32 name) {
    u32* p = by_name.find(name);
    return p ? ds[*p - 1] : nullptr;
  }
  void copy_from(Overlay& o) {
    clear();
    for (u32 i = 0; i < o.ds.n; i++) add(o.ds[i]);
  }
};

enum LBool : int { L_FALSE = 0, L_TRUE = 1, L_UNDEF = 2 };

// Debugging: print a term to stderr.
void dbg_term(RStore& S, const char* label, E e);
extern bool g_trace;

struct RK {
  RStore S;
  int format = 32;               // 31: Lean 4.37 rules; 32: Lean 4.38 rules

  // ---- environment
  u32 cur_task = NONE;           // the record being checked: its own names are not visible
  bool cur_is_block = false;     // the record is an inductive block: `hidden` says what is not visible
  u32 cur_block = NONE;          // ... and this is the declaration of its first type
  GenMap hidden;                 // names of export records the kernel is defining right now
  // What is known to be well typed already, as the file states it: 1: the types
  // of the block; 2: its constructors, too; 3: and its recursors
  // (FK::check_block). Only what is compared with the file in the end, or taken
  // from it, may go by this.
  u32 typed = 0;
  Overlay* env = nullptr;        // constants made by the kernel, looked up first
  Overlay ov_main;
  bool quot_init = false;
  bool saw_forward_ref = false;
  // The file is still being read: nothing from this record on is there but the
  // block that is checked, and what is not accepted now has its turn later.
  bool early = false;
  // The names that a block's terms are searched for: those of WK, or while the
  // file is read what is there of them by now. One that is not does not occur
  // in the block either.
  struct BlockNames { u32 nested, outParam, semiOutParam, optParam, autoParam; } marks = {};
  void find_marks();

  // ---- type checker state (Lean's type_checker)
  GenMap c_infer[2], c_whnf_core, c_whnf, c_success, c_unequal, c_failure, c_unfold, c_unit_like;
  GenMap c_major;                // recursor name -> inductive type of its major premise
  GenMap c_rule;                 // (recursor with fixed arguments, rule) -> body awaiting fields
  E sized_list = NONE;           // last list seen all the way to nil
  u64 list_size = 0;
  bool eager_reduce = false;
  // Steps left before OutOfFuel; unlimited unless a caller sets a budget.
  u64 fuel = ~0ull;
  FORCE_INLINE void tick() {
    if (UNLIKELY(--fuel == 0)) out_of_fuel();
  }
  bool check_lparams = false;
  const u32* lparams = nullptr;
  u32 nlparams = 0;
  Vec<E> stk;                    // argument and binder buffers
  Vec<Lv> lstk;
  E wkc[96];                     // constants built once per task

  void init();
  void begin_task(u32 task, bool names_apart);

  // environment
  const Decl* find(u32 name);
  const Decl* get(u32 name);                 // throws when unknown
  void check_name(u32 name);
  E ci_type(const Decl* d) { return d->task == LOCAL_TASK ? d->type : S.import(d->type); }
  E ci_value(const Decl* d) { return d->task == LOCAL_TASK ? d->value : S.import(d->value); }
  E ci_rule_rhs(const Decl* d, u32 rhs) { return d->task == LOCAL_TASK ? rhs : S.import(rhs); }
  bool has_eta(u32 name);
  u32 major_induct(const Decl* rec);
  E instantiate_type_lparams(const Decl* d, const Lv* ls, u32 n);
  E instantiate_value_lparams(const Decl* d, const Lv* ls, u32 n);

  // type checker
  void new_tc();                             // a fresh type_checker: empty caches
  E infer(E e) { return infer_type_core(e, true); }
  E check(E e, const u32* lps, u32 nlps);
  // Terms that begin with the same lambdas: their types, as they stand in the
  // term, and the variables made for them; and the universe parameters that these
  // may mention.
  struct Lambdas { Vec<E> doms, fvs; const u32* lps = nullptr; u32 nlps = 0; };
  void check_next(E e, const u32* lps, u32 nlps, Lambdas& before);
  E check_ignore_undefined_universes(E e);
  E whnf(E e);
  E whnf_core(E e, bool cheap_rec = false, bool cheap_proj = false) {
    return whnf_core_cached(e, cheap_rec, cheap_proj, true);
  }
  bool is_def_eq(E t, E s);
  bool is_prop(E e);
  E ensure_sort(E e) { return ensure_sort_core(e); }
  E ensure_type(E e) { return ensure_sort_core(infer(e)); }
  E ensure_sort_core(E e);
  E ensure_pi_core(E e);

  E wk_const(u32 which, u32 name);

 private:
  void check_level(Lv l);
  E infer_type_core(E e, bool infer_only);
  E infer_constant(E e, bool infer_only);
  E infer_lambda(E e, bool infer_only);
  E infer_pi(E e, bool infer_only);
  E infer_app(E e, bool infer_only);
  E infer_let(E e, bool infer_only);
  E infer_proj(E e, bool infer_only);
  E infer_lit(E e);
  E whnf_core_cached(E e, bool cheap_rec, bool cheap_proj, bool update_cache);
  bool reduce_proj_core(E c, u32 sname, u32 idx, E* out);
  bool reduce_proj(E e, bool cheap_rec, bool cheap_proj, E* out);
  bool reduce_recursor(E e, bool cheap_rec, bool cheap_proj, E* out);
  bool inductive_reduce_rec(E e, bool cheap_rec, bool cheap_proj, E* out);
  bool quot_reduce_rec(E e, E* out);
  E to_cnstr_when_K(const Decl* induct, u32 nparams, E e, bool cheap_rec, bool cheap_proj);
  E to_cnstr_when_structure(const Decl* induct, const Decl* rec, E e, bool cheap_rec, bool cheap_proj);
  const Decl* is_delta(E e);
  bool unfold_definition_core(E e, E* out);
  E beta(E f, u32 base, bool cheap);
  bool unfold_definition(E e, E* out, bool cheap = false);
  E nat_translation(E fn, E arg);
  bool reduce_list(E e, E* out);
  bool reduce_length(E e, E* out);
  bool reduce_nat(E e, E* out);
  bool nat_arg(E e, const BN** v);
  bool is_nat_lit_ext(E e);
  bool is_def_eq_core(E t, E s);
  bool is_def_eq_binding(E t, E s);
  bool is_def_eq_levels(const u32* l1, const u32* l2);
  LBool quick_is_def_eq(E t, E s);
  bool is_def_eq_args(E t, E s);
  bool eta_expand_iota_reduce_recursor(E s, E* out);
  bool try_eta_expansion_core(E t, E s);
  bool try_eta_struct_core(E t, E s);
  bool is_def_eq_app(E t, E s);
  LBool is_def_eq_proof_irrel(E t, E s);
  bool failed_before(E t, E s);
  void cache_failure(E t, E s);
  bool succeeded_before(E t, E s);
  void cache_success(E t, E s);
  bool try_unfold_proj_app(E e, E* out);
  enum Status { ST_CONTINUE, ST_UNKNOWN, ST_EQUAL, ST_DIFF };
  Status lazy_delta_reduction_step(E& t_n, E& s_n);
  LBool is_def_eq_offset(E t, E s);
  bool is_nat_zero(E t);
  bool is_nat_succ(E t, E* pred);
  LBool lazy_delta_reduction(E& t_n, E& s_n);
  bool lazy_delta_proj_reduction(E& t_n, E& s_n, u32 sname, u32 idx);
  bool is_unit_like(E t);
  bool is_unit_like_core(E t);
  bool is_def_eq_unit_like(E t, E s);
  E string_lit_bytes(E e);
  E string_lit_to_constructor(E e);
  LBool try_string_lit_expansion_core(E t, E s);
  E byte_array_lit_data(E e);

 public:
  // ---- declarations (ref_decl.cpp, ref_ind.cpp)
  // Checks every declaration of one record of the export. Throws KernelError
  // when one is not accepted. For `typed` see the field.
  void check_task(u32 task, u32 typed = 0);
  void check_constant_val(const Decl* d);
  void check_plain(const Decl* d);
  void check_induct_record(u32 task, const Decl* T);
  void check_block(u32 task, const Decl* T, bool names_apart);
  void check_ctor_record(const Decl* C);
  void check_rec_record(const Decl* R);
  void check_missing_recursor(u32 name);
  [[noreturn]] void unknown_constant(u32 name);
  void check_quot(const Decl* d);
  Overlay ov_new, ov_tmp;
  GenMap c_visit, c_replace;
  const Decl* failed_decl = nullptr;   // the declaration being checked, for messages
};
