// The reference kernel's type checker: Lean 4.38's kernel/type_checker.cpp,
// function by function. Where Lean compares or caches expressions with `==`,
// this compares S.key(): the id of the term up to binder names.
#include "ref.h"
#include "order.h"
#include "prelude.h"
#include "wk.h"

void out_of_fuel() { throw OutOfFuel{}; }

#define C_(id) wk_const(WKI_##id, WK.id)

static const u64 NAT_MAX_SIZE = 128ull * 1024 * 1024;   // LEAN_NAT_MAX_SIZE's default

// lean_nat_size_in_bytes: one word for a number that fits one.
static FORCE_INLINE u64 nat_size_in_bytes(const BN* b) { return (u64)(b->n ? b->n : 1) * 8; }

void RK::init() {
  S.init();
  env = &ov_main;
}

void RK::begin_task(u32 task, bool names_apart) {
  S.reset(names_apart);
  cur_task = task;
  hidden.clear();
  ov_main.clear();
  env = &ov_main;
  stk.clear();
  lstk.clear();
  c_major.clear();
  c_rule.clear();
  for (u32 i = 0; i < WKI_COUNT; i++) wkc[i] = NONE;
  new_tc();
}

void RK::new_tc() {
  c_infer[0].clear();
  c_infer[1].clear();
  c_whnf_core.clear();
  c_whnf.clear();
  sized_list = NONE;
  c_success.clear();
  c_unequal.clear();
  c_failure.clear();
  c_unfold.clear();
  c_unit_like.clear();
  eager_reduce = false;
  check_lparams = false;
  lparams = nullptr;
  nlparams = 0;
}

E RK::wk_const(u32 which, u32 name) {
  if (wkc[which] == NONE) wkc[which] = S.mk_const(name, nullptr, 0);
  return wkc[which];
}

// ---------------------------------------------------------------------------
// Environment.

const Decl* RK::find(u32 name) {
  if (const Decl* d = env->find(name)) return d;
  if (name >= G.nnames) return nullptr;
  u32 di = G.decl_at(name);
  if (di == NONE) return nullptr;
  const Decl* d = &G.decls[di];
  if (d->safety != SAFE) return nullptr;       // unsafe and partial constants are never replayed
  if (d->task == cur_task) {
    if (!cur_is_block) return nullptr;          // a declaration does not see itself
  }
  if (hidden.count && hidden.has(name)) return nullptr;
  // Nor are the recursors of a block there while it is being added.
  if (cur_is_block && d->kind == DK_REC && rep_of(d) == cur_block) return nullptr;
  if (d->task >= cur_task) {
    if (early) return nullptr;
    saw_forward_ref = true;
  }
  return d;
}

const Decl* RK::get(u32 name) {
  const Decl* d = find(name);
  if (!d) unknown_constant(name);
  return d;
}

void RK::check_name(u32 name) {
  if (find(name)) kfail("constant already declared");
}

bool RK::has_eta(u32 name) {
  const Decl* d = get(name);
  return d->kind == DK_INDUCT && (d->flags & IF_ETA);
}

E RK::instantiate_type_lparams(const Decl* d, const Lv* ls, u32 n) {
  if (d->nlp != n) kfail("universe level count mismatch");
  E t = ci_type(d);
  if (n == 0 || !S.has_lparam(t)) return t;
  return S.instantiate_lparams(t, d->lps, ls, n);
}

E RK::instantiate_value_lparams(const Decl* d, const Lv* ls, u32 n) {
  if (d->nlp != n) kfail("universe level count mismatch");
  E v = ci_value(d);
  if (n == 0 || !S.has_lparam(v)) return v;
  return S.instantiate_lparams(v, d->lps, ls, n);
}

// ---------------------------------------------------------------------------
// Inference.

E RK::ensure_sort_core(E e) {
  if (S.tag(e) == T_SORT) return e;
  E n = whnf(e);
  if (S.tag(n) == T_SORT) return n;
  kfail("type expected");
}

E RK::ensure_pi_core(E e) {
  if (S.tag(e) == T_PI) return e;
  E n = whnf(e);
  if (S.tag(n) == T_PI) return n;
  kfail("function expected");
}

void RK::check_level(Lv l) {
  if (check_lparams) {
    if (S.lv.undef_param(l, lparams, nlparams) != NONE) kfail("undefined universe level parameter");
  }
}

E RK::infer_constant(E e, bool infer_only) {
  const Decl* info = get(S.const_name(e));
  const u32* ls = S.const_lvls(e);
  u32 nls = ls[0];
  if (info->nlp != nls) kfail("incorrect number of universe levels");
  if (!infer_only) {
    // Unsafe and partial constants are not in the environment at all.
    for (u32 i = 0; i < nls; i++) check_level(S.const_lvls(e)[1 + i]);
  }
  // The level list may move while the type is imported: copy it.
  Lv tmp[8];
  Vec<Lv> big;
  Lv* lv = tmp;
  if (nls > 8) {
    big.resize(nls);
    lv = big.d;
  }
  for (u32 i = 0; i < nls; i++) lv[i] = S.const_lvls(e)[1 + i];
  return instantiate_type_lparams(info, lv, nls);
}

E RK::infer_lambda(E e, bool infer_only) {
  u32 base = stk.n;
  while (S.tag(e) == T_LAM) {
    E d = S.instantiate_rev(S.bind_dom(e), stk.d + base, stk.n - base);
    if (!infer_only) ensure_sort_core(infer_type_core(d, infer_only));
    E fvar = S.new_local(S.bind_ni(e), d);
    stk.push(fvar);
    e = S.bind_body(e);
  }
  E r = infer_type_core(S.instantiate_rev(e, stk.d + base, stk.n - base), infer_only);
  r = S.cheap_beta_reduce(r);
  r = S.mk_binding(false, stk.d + base, stk.n - base, r);
  stk.n = base;
  return r;
}

E RK::infer_pi(E e, bool infer_only) {
  u32 base = stk.n, lbase = lstk.n;
  while (S.tag(e) == T_PI) {
    E d = S.instantiate_rev(S.bind_dom(e), stk.d + base, stk.n - base);
    E t1 = ensure_sort_core(infer_type_core(d, infer_only));
    lstk.push(S.sort_level(t1));
    E fvar = S.new_local(S.bind_ni(e), d);
    stk.push(fvar);
    e = S.bind_body(e);
  }
  e = S.instantiate_rev(e, stk.d + base, stk.n - base);
  E s = ensure_sort_core(infer_type_core(e, infer_only));
  Lv r = S.sort_level(s);
  u32 i = lstk.n;
  while (i > lbase) {
    --i;
    r = S.lv.mk_imax(lstk[i], r);
  }
  stk.n = base;
  lstk.n = lbase;
  return S.mk_sort(r);
}

// `eagerReduce _ _`
static bool is_eager_reduce(RStore& S, E e) {
  return S.is_const(S.get_app_fn(e), WK.eagerReduce) && S.get_app_num_args(e) == 2;
}

E RK::infer_app(E e, bool infer_only) {
  if (!infer_only) {
    E f_type = ensure_pi_core(infer_type_core(S.app_fn(e), infer_only));
    E a_type = infer_type_core(S.app_arg(e), infer_only);
    E d_type = S.bind_dom(f_type);
    if (is_eager_reduce(S, S.app_arg(e))) {
      bool saved = eager_reduce;
      eager_reduce = true;
      bool ok = is_def_eq(a_type, d_type);
      eager_reduce = saved;
      if (!ok) kfail("application type mismatch");
    } else if (!is_def_eq(a_type, d_type)) {
      kfail("application type mismatch");
    }
    return S.instantiate1(S.bind_body(f_type), S.app_arg(e));
  } else {
    u32 base = stk.n;
    E f = S.get_app_args(e, stk);
    u32 nargs = stk.n - base;
    E f_type = infer_type_core(f, true);
    u32 j = 0;
    for (u32 i = 0; i < nargs; i++) {
      if (S.tag(f_type) == T_PI) {
        f_type = S.bind_body(f_type);
      } else {
        f_type = S.instantiate_rev(f_type, stk.d + base + j, i - j);
        f_type = ensure_pi_core(f_type);
        f_type = S.bind_body(f_type);
        j = i;
      }
    }
    E r = S.instantiate_rev(f_type, stk.d + base + j, nargs - j);
    stk.n = base;
    return r;
  }
}

E RK::infer_let(E e, bool infer_only) {
  u32 base = stk.n;
  while (S.tag(e) == T_LET) {
    E type = S.instantiate_rev(S.n[e].a, stk.d + base, stk.n - base);
    E val = S.instantiate_rev(S.n[e].b, stk.d + base, stk.n - base);
    if (!infer_only) {
      ensure_sort_core(infer_type_core(type, infer_only));
      E val_type = infer_type_core(val, infer_only);
      if (!is_def_eq(val_type, type)) kfail("let value type mismatch");
    }
    E fvar = S.new_local(S.names_matter ? S.let_name[e] : 0, type, val);
    stk.push(fvar);
    e = S.n[e].c;
  }
  E r = infer_type_core(S.instantiate_rev(e, stk.d + base, stk.n - base), infer_only);
  r = S.cheap_beta_reduce(r);
  r = S.mk_binding(false, stk.d + base, stk.n - base, r, true);
  stk.n = base;
  return r;
}

E RK::infer_proj(E e, bool infer_only) {
  E type = whnf(infer_type_core(S.n[e].c, infer_only));
  u32 idx = S.n[e].b;
  if (idx == 0xFFFFFFFFu) kfail("invalid projection");
  u32 base = stk.n;
  E I = S.get_app_args(type, stk);
  u32 nargs = stk.n - base;
  if (S.tag(I) != T_CONST) kfail("invalid projection");
  u32 I_name = S.const_name(I);
  if (I_name != S.n[e].a) kfail("invalid projection");
  const Decl* I_info = get(I_name);
  if (I_info->kind != DK_INDUCT) kfail("invalid projection");
  const u32* ctors = I_info->ext + 1 + I_info->ext[0];
  bool is_prop_type = false;
  if (format >= 32) {
    if (!(I_info->flags & IF_PROJECTIONS)) kfail("invalid projection");
    if (nargs != I_info->n1) kfail("invalid projection");
  } else {
    // Lean 4.37: any one-constructor type; out of a proposition only proofs.
    if (ctors[0] != 1 || (u64)nargs != (u64)I_info->n1 + I_info->n2) kfail("invalid projection");
  }
  if (ctors[0] != 1) kfail("invalid projection");
  const Decl* c_info = get(ctors[1]);
  Lv tmp[8];
  Vec<Lv> big;
  Lv* lv = tmp;
  u32 nls = S.const_lvls(I)[0];
  if (nls > 8) {
    big.resize(nls);
    lv = big.d;
  }
  for (u32 i = 0; i < nls; i++) lv[i] = S.const_lvls(I)[1 + i];
  E r = instantiate_type_lparams(c_info, lv, nls);
  for (u32 i = 0; i < I_info->n1; i++) {
    r = whnf(r);
    if (S.tag(r) != T_PI) kfail("invalid projection");
    r = S.instantiate1(S.bind_body(r), stk[base + i]);
  }
  stk.n = base;
  if (format < 32) is_prop_type = is_prop(type);
  for (u32 i = 0; i < idx; i++) {
    r = whnf(r);
    if (S.tag(r) != T_PI) kfail("invalid projection");
    if (S.has_loose_bvars(S.bind_body(r))) {
      if (is_prop_type && !is_prop(S.bind_dom(r))) kfail("invalid projection");
      r = S.instantiate1(S.bind_body(r), S.mk_proj(I_name, i, S.n[e].c));
    } else {
      r = S.bind_body(r);
    }
  }
  r = whnf(r);
  if (S.tag(r) != T_PI) kfail("invalid projection");
  r = S.bind_dom(r);
  if (is_prop_type && !is_prop(r)) kfail("invalid projection");
  return r;
}

// A literal has a type only in a prelude that gives it one (prelude.h). The
// lookups make the type's declaration a dependency like any constant's.
E RK::infer_lit(E e) {
  u32 t = S.tag(e);
  if (t == T_NAT) {
    if (!P.nat_ok) kfail("number literal, but Nat is not Lean's Nat");
    get(WK.Nat);
    if (!S.nat_is_small(e) && nat_size_in_bytes(S.nat_big(e)) > NAT_MAX_SIZE) kfail("numeral too large");
    return C_(Nat);
  }
  if (t == T_STR) {
    if (P.str == STR_BAD) kfail("string literal, but String is not Lean's String");
    get(WK.String);
    if (P.str == STR_UNKNOWN) decline("string literal with a String type that is not a known Lean release's");
    if (P.str_by_oflist) {
      get(WK.String_ofList);
      get(WK.Char_ofNat);
      get(WK.List_cons);
      get(WK.List_nil);
      get(WK.Nat);
    }
    return C_(String);
  }
  if (P.bytes == STR_BAD) kfail("byte array literal, but ByteArray is not Lean's ByteArray");
  get(WK.ByteArray);
  if (P.bytes == STR_UNKNOWN) decline("byte array literal with a ByteArray type that is not a known Lean release's");
  return C_(ByteArray);
}

E RK::infer_type_core(E e, bool infer_only) {
  if (S.has_loose_bvars(e)) kfail("loose bound variable");
  CHECK_STACK();
  tick();
  u64 k = S.key(e);
  if (u32* hit = c_infer[infer_only].find(k)) return *hit;
  E r;
  switch (S.tag(e)) {
    case T_NAT: case T_STR: case T_BYTES: r = infer_lit(e); break;
    case T_MDATA: r = infer_type_core(S.n[e].a, infer_only); break;
    case T_PROJ: r = infer_proj(e, infer_only); break;
    case T_FVAR: r = S.local(e).type; break;
    case T_SORT:
      if (!infer_only) check_level(S.sort_level(e));
      r = S.mk_sort(S.lv.succ(S.sort_level(e)));
      break;
    case T_CONST: r = infer_constant(e, infer_only); break;
    case T_LAM: r = infer_lambda(e, infer_only); break;
    case T_PI: r = infer_pi(e, infer_only); break;
    case T_APP: r = infer_app(e, infer_only); break;
    case T_LET: r = infer_let(e, infer_only); break;
    default: bug(__FILE__, __LINE__, "bound variable in infer");
  }
  bool found;
  u32* slot = c_infer[infer_only].slot(k, &found);
  if (!found) *slot = r;
  return r;
}

E RK::check(E e, const u32* lps, u32 nlps) {
  bool s_check = check_lparams;
  const u32* s_lps = lparams;
  u32 s_n = nlparams;
  check_lparams = true;
  lparams = lps;
  nlparams = nlps;
  E r = infer_type_core(e, false);
  check_lparams = s_check;
  lparams = s_lps;
  nlparams = s_n;
  return r;
}

// As `check`, for one of many terms that begin with the same lambdas, and
// nobody asks for its type. What the term before has in the same place, under
// the same binders, has been checked, and its variable will do for this term.
void RK::check_next(E e, const u32* lps, u32 nlps, Lambdas& before) {
#ifdef PLU_DEBUG
  const E whole = e;
#endif
  const bool s_check = check_lparams;
  const u32* const s_lps = lparams;
  const u32 s_n = nlparams;
  check_lparams = true;
  lparams = lps;
  nlparams = nlps;
  Vec<E>&doms = before.doms, &fvs = before.fvs;
  if (nlps != before.nlps || (nlps && memcmp(lps, before.lps, (size_t)nlps * 4) != 0)) doms.n = fvs.n = 0;
  before.lps = lps;
  before.nlps = nlps;
  u32 same = 0;
  while (same < doms.n && S.tag(e) == T_LAM && S.bind_dom(e) == doms[same]) {
    e = S.bind_body(e);
    same++;
  }
  doms.n = fvs.n = same;
  while (S.tag(e) == T_LAM) {
    const E dom = S.bind_dom(e), d = S.instantiate_rev(dom, fvs.d, fvs.n);
    ensure_sort_core(infer_type_core(d, false));
    doms.push(dom);
    fvs.push(S.new_local(S.bind_ni(e), d));
    e = S.bind_body(e);
  }
  infer_type_core(S.instantiate_rev(e, fvs.d, fvs.n), false);
  check_lparams = s_check;
  lparams = s_lps;
  nlparams = s_n;
#ifdef PLU_DEBUG
  check(whole, lps, nlps);
#endif
}

E RK::check_ignore_undefined_universes(E e) {
  bool s_check = check_lparams;
  check_lparams = false;
  E r = infer_type_core(e, false);
  check_lparams = s_check;
  return r;
}

bool RK::is_prop(E e) {
  E s = ensure_sort_core(infer(e));
  return S.lv.normalizes_to_zero(S.sort_level(s));
}

// ---------------------------------------------------------------------------
// Literals as constructor applications.

E RK::string_lit_bytes(E e) { return S.mk_bytes(S.str_value(e)); }

// Lean 4.37: `String.ofList [Char.ofNat c₁, ..]` for the code points of the literal.
E RK::string_lit_to_constructor(E e) {
  const Str* str = S.str_value(e);
  Lv zero = S.lv.zero;
  E char_t = C_(Char);
  E cons = S.mk_app(S.mk_const(WK.List_cons, &zero, 1), char_t);
  E r = S.mk_app(S.mk_const(WK.List_nil, &zero, 1), char_t);
  E of_nat = C_(Char_ofNat);
  // code points, last first; the reader has checked the bytes are UTF-8
  const u8* p = str->s;
  u32 i = str->len;
  while (i > 0) {
    u32 j = i - 1;
    while (j > 0 && (p[j] & 0xC0) == 0x80) j--;
    u32 c = p[j];
    u32 n = i - j;
    if (n == 2) c = ((c & 0x1F) << 6) | (p[j + 1] & 0x3F);
    else if (n == 3) c = ((c & 0x0F) << 12) | ((p[j + 1] & 0x3F) << 6) | (p[j + 2] & 0x3F);
    else if (n >= 4) c = ((c & 0x07) << 18) | ((p[j + 1] & 0x3F) << 12) | ((p[j + 2] & 0x3F) << 6) | (p[j + 3] & 0x3F);
    r = S.mk_app(S.mk_app(cons, S.mk_app(of_nat, S.mk_nat_u64(c))), r);
    i = j;
  }
  return S.mk_app(C_(String_ofList), r);
}

E RK::byte_array_lit_data(E e) {
  const Str* b = S.str_value(e);
  Lv zero = S.lv.zero;
  E uint8 = C_(UInt8);
  E cons = S.mk_app(S.mk_const(WK.List_cons, &zero, 1), uint8);
  E r = S.mk_app(S.mk_const(WK.List_nil, &zero, 1), uint8);
  E of_nat = C_(UInt8_ofNat);
  u32 i = b->len;
  while (i > 0) {
    i--;
    r = S.mk_app(S.mk_app(cons, S.mk_app(of_nat, S.mk_nat_u64(b->s[i]))), r);
  }
  return S.mk_app(S.mk_app(S.mk_const(WK.Array_mk, &zero, 1), uint8), r);
}

// ---------------------------------------------------------------------------
// Recursors and projections.

// The inductive type of a recursor's major premise, read off its type.
u32 RK::major_induct(const Decl* rec) {
  if (u32* hit = c_major.find(rec->name)) return *hit;
  E t = ci_type(rec);
  u32 major_idx = rec->n1 + rec->n3 + rec->n4 + rec->n2;
  u32 r = NONE;
  for (u32 i = 0; i < major_idx; i++) {
    if (S.tag(t) != T_PI) goto done;
    t = S.bind_body(t);
  }
  if (S.tag(t) == T_PI) {
    E h = S.get_app_fn(S.bind_dom(t));
    if (S.tag(h) == T_CONST) r = S.const_name(h);
  }
done:
  c_major.put(rec->name, r);
  return r;
}

E RK::to_cnstr_when_K(const Decl* induct, u32 nparams, E e, bool cheap_rec, bool cheap_proj) {
  E ty = infer(e);
  E app_type = cheap_rec ? whnf_core(ty, cheap_rec, cheap_proj) : whnf(ty);
  E app_type_I = S.get_app_fn(app_type);
  if (S.tag(app_type_I) != T_CONST || S.const_name(app_type_I) != induct->name) return e;
  // mk_nullary_cnstr
  const u32* ctors = induct->ext + 1 + induct->ext[0];
  if (ctors[0] == 0) return e;
  u32 base = stk.n;
  S.get_app_args(app_type, stk);
  u32 nargs = stk.n - base;
  if (nargs < nparams) {
    stk.n = base;
    return e;
  }
  E c = S.mk_const(ctors[1], S.const_lvls(app_type_I) + 1, S.const_lvls(app_type_I)[0]);
  E new_cnstr_app = S.mk_app_n(c, stk.d + base, nparams);
  stk.n = base;
  E new_type = infer(new_cnstr_app);
  if (!is_def_eq(app_type, new_type)) return e;
  return new_cnstr_app;
}

E RK::to_cnstr_when_structure(const Decl* induct, const Decl* rec, E e, bool cheap_rec, bool cheap_proj) {
  if (!(induct->flags & IF_ETA)) return e;
  {
    E fn = S.get_app_fn(e);
    if (S.tag(fn) == T_CONST) {
      const Decl* c = find(S.const_name(fn));
      if (c && c->kind == DK_CTOR) return e;
    }
  }
  E ty = infer(e);
  E e_type = cheap_rec ? whnf_core(ty, cheap_rec, cheap_proj) : whnf(ty);
  if (!S.is_const(S.get_app_fn(e_type), induct->name)) return e;
  if (format < 32) {
    // Lean 4.37: no eta for a proposition that is not a singleton. A recursor
    // with as many universe parameters as its first type eliminates into
    // Prop only.
    if (rec->ext[0] == 0) kfail("recursor without types");
    if (rec->nlp == get(rec->ext[1])->nlp) return e;
  }
  // expand_eta_struct
  E I = S.get_app_fn(e_type);
  const u32* ctors = induct->ext + 1 + induct->ext[0];
  if (ctors[0] == 0) return e;
  const Decl* ctor = get(ctors[1]);
  if (ctor->kind != DK_CTOR) kfail("constructor expected");
  u32 base = stk.n;
  S.get_app_args(e_type, stk);
  u32 nargs = stk.n - base;
  u32 np = ctor->n3;
  if (nargs < np) kfail("structure type lacks parameters");
  E result = S.mk_const(ctors[1], S.const_lvls(I) + 1, S.const_lvls(I)[0]);
  result = S.mk_app_n(result, stk.d + base, np);
  stk.n = base;
  u32 I_name = S.const_name(I);
  for (u32 i = 0; i < ctor->n4; i++) result = S.mk_app(result, S.mk_proj(I_name, i, e));
  return result;
}

bool RK::inductive_reduce_rec(E e, bool cheap_rec, bool cheap_proj, E* out) {
  E rec_fn = S.get_app_fn(e);
  if (S.tag(rec_fn) != T_CONST) return false;
  const Decl* rec = find(S.const_name(rec_fn));
  if (!rec) {
    // A later declaration can reach the missing recursor by unfolding a
    // definition. Treating its application as stuck can make a valid
    // projection look ill typed before we check the definition itself.
    check_missing_recursor(S.const_name(rec_fn));
    return false;
  }
  if (rec->kind != DK_REC) return false;
  const u32* rules = rec->ext + 1 + rec->ext[0];
  u32 nrules = rules[0];
  if (nrules == 0) return false;
  u32 induct_name = major_induct(rec);
  if (induct_name == NONE) return false;
  const Decl* induct = find(induct_name);
  if (!induct || induct->kind != DK_INDUCT) return false;
  if (format >= 32 && !(induct->flags & IF_LARGE_ELIM)) return false;
  u32 base = stk.n;
  S.get_app_args(e, stk);
  u32 nargs = stk.n - base;
  const u64 pos = (u64)rec->n1 + rec->n3 + rec->n4 + rec->n2;
  if (pos >= nargs) {
    stk.n = base;
    return false;
  }
  const u32 major_idx = (u32)pos;
  E major = stk[base + major_idx];
  if (rec->flags & RF_K) major = to_cnstr_when_K(induct, rec->n1, major, cheap_rec, cheap_proj);
  if (S.tag(major) == T_NAT) {
    // The literal is already in weak head normal form. Check it as
    // usual without caching a new type inference for every predecessor.
    tick();
    infer_lit(major);
  } else if (!is_prop(infer(major))) {
    major = cheap_rec ? whnf_core(major, cheap_rec, cheap_proj) : whnf(major);
  }
  E predecessor = NONE;
  if (S.tag(major) == T_NAT && P.nat_ok) {
    if (S.nat_is_small(major)) {
      const u64 n = S.nat_small(major);
      if (n) predecessor = S.mk_nat_u64(n - 1);
    } else predecessor = S.mk_nat(bn_pred(S.arena, S.nat_big(major)));
    major = predecessor == NONE ? C_(Nat_zero) : C_(Nat_succ);
  } else if (S.tag(major) == T_STR && format < 32) {
    if (P.str_expand) {
      E c = string_lit_to_constructor(major);
      major = cheap_rec ? whnf_core(c, cheap_rec, cheap_proj) : whnf(c);
    }
  } else {
    major = to_cnstr_when_structure(induct, rec, major, cheap_rec, cheap_proj);
  }
  // get_rec_rule_for
  E mfn = S.get_app_fn(major);
  if (S.tag(mfn) != T_CONST) {
    stk.n = base;
    return false;
  }
  const u32* rule = nullptr;
  for (u32 i = 0; i < nrules; i++) {
    if (rules[1 + 3 * i] == S.const_name(mfn)) {
      rule = rules + 1 + 3 * i;
      break;
    }
  }
  if (!rule) {
    stk.n = base;
    return false;
  }
  u32 mbase = stk.n;
  if (predecessor != NONE) stk.push(predecessor);
  else S.get_app_args(major, stk);
  u32 nmajor = stk.n - mbase;
  u32 nfields = rule[1];
  if (nfields > nmajor || S.const_lvls(rec_fn)[0] != rec->nlp) {
    stk.n = base;
    return false;
  }
  // A recursive call keeps the levels, parameters, motives and minors.
  // Its indices and major premise determine which rule and fields to use.
  const u32 nfixed = rec->n1 + rec->n3 + rec->n4;
  const u32 fields = mbase + nmajor - nfields;
  auto body = [&]() {
    E r = ci_rule_rhs(rec, rule[2]);
    for (u32 i = 0; i < nfixed + nfields; i++) {
      if (S.tag(r) != T_LAM) kfail("recursor rule is not a function of its arguments");
      r = S.bind_body(r);
    }
    if (!rec->nlp || !S.has_lparam(r)) return r;
    Lv tmp[8];
    Vec<Lv> big;
    Lv* lv = tmp;
    u32 nls = S.const_lvls(rec_fn)[0];
    if (nls > 8) {
      big.resize(nls);
      lv = big.d;
    }
    for (u32 i = 0; i < nls; i++) lv[i] = S.const_lvls(rec_fn)[1 + i];
    return S.instantiate_lparams(r, rec->lps, lv, nls, false);
  };
  E fixed = e;
  for (u32 i = nfixed; i < nargs; i++) fixed = S.app_fn(fixed);
  E rhs;
  if (rec->task != LOCAL_TASK && !S.has_loose_bvars(fixed)) {
    // Closed arguments can be substituted under the fields without
    // lifting. The key includes the rule even for a nullary constructor.
    const u64 key = (u64)fixed << 32 | (u32)(rule - rules);
    if (u32* old = c_rule.find(key)) rhs = *old;
    else {
      rhs = S.instantiate_core(body(), nfields, stk.d + base, nfixed, true);
      // Reduce a fully applied minor once per rule, with the fields
      // still loose. Leave partial applications to beta so it can see
      // all arguments together, e.g. for a repeated function in Nat.rec.
      if (nfields && S.is_app(rhs)) {
        const u32 begin = stk.n;
        E b = S.get_app_rev_args(rhs, stk);
        u32 i = begin;
        while (i < stk.n && S.tag(b) == T_LAM) {
          b = S.bind_body(b);
          i++;
        }
        if (i == stk.n && S.tag(b) != T_LAM)
          rhs = S.instantiate(b, stk.d + begin, stk.n - begin);
        stk.n = begin;
      }
      c_rule.put(key, rhs);
    }
    rhs = S.instantiate_rev(rhs, stk.d + fields, nfields);
  } else {
    const u32 start = stk.n;
    for (u32 i = 0; i < nfixed; i++) stk.push(stk[base + i]);
    for (u32 i = 0; i < nfields; i++) stk.push(stk[fields + i]);
    rhs = S.instantiate_rev(body(), stk.d + start, nfixed + nfields);
  }
  if (nargs > major_idx + 1) {
    rhs = S.mk_app_n(rhs, stk.d + base + major_idx + 1, nargs - major_idx - 1);
  }
  stk.n = base;
  *out = rhs;
  return true;
}

bool RK::quot_reduce_rec(E e, E* out) {
  E fn = S.get_app_fn(e);
  if (S.tag(fn) != T_CONST) return false;
  u32 mk_pos, arg_pos;
  if (S.const_name(fn) == WK.Quot_lift) {
    mk_pos = 5;
    arg_pos = 3;
  } else if (S.const_name(fn) == WK.Quot_ind) {
    mk_pos = 4;
    arg_pos = 3;
  } else {
    return false;
  }
  u32 base = stk.n;
  S.get_app_args(e, stk);
  u32 nargs = stk.n - base;
  if (nargs <= mk_pos) {
    stk.n = base;
    return false;
  }
  E mk = whnf(stk[base + mk_pos]);
  E mk_fn = S.get_app_fn(mk);
  if (S.tag(mk_fn) != T_CONST || S.const_name(mk_fn) != WK.Quot_mk || S.get_app_num_args(mk) != 3) {
    stk.n = base;
    return false;
  }
  E f = stk[base + arg_pos];
  E r = S.mk_app(f, S.app_arg(mk));
  u32 elim_arity = mk_pos + 1;
  if (nargs > elim_arity) r = S.mk_app_n(r, stk.d + base + elim_arity, nargs - elim_arity);
  stk.n = base;
  *out = r;
  return true;
}

bool RK::reduce_recursor(E e, bool cheap_rec, bool cheap_proj, E* out) {
  if (quot_init) {
    if (quot_reduce_rec(e, out)) return true;
  }
  return inductive_reduce_rec(e, cheap_rec, cheap_proj, out);
}

bool RK::reduce_proj_core(E c, u32 sname, u32 idx, E* out) {
  // String and ByteArray have eta, so recursors on their literals need only
  // these projections. The second field of a string, a proof, stays.
  if (S.tag(c) == T_STR) {
    if (format < 32) {
      // Lean 4.37: the literal as `String.ofList [..]`, then as any structure.
      if (!P.str_expand) return false;
      c = whnf(string_lit_to_constructor(c));
    } else {
      if (sname == WK.String && idx == 0) {
        if (P.str == STR_OK) {
          *out = string_lit_bytes(c);
          return true;
        }
        // As in infer_lit: shaped like Lean's String but not a known
        // release's. Decline rather than leave the projection stuck and
        // falsely reject a valid file.
        if (P.str == STR_UNKNOWN)
          decline("string literal with a String type that is not a known Lean release's");
      }
      return false;
    }
  }
  if (S.tag(c) == T_BYTES) {
    if (sname == WK.ByteArray && idx == 0) {
      if (P.bytes_data) {
        *out = byte_array_lit_data(c);
        return true;
      }
      if (P.bytes == STR_UNKNOWN)
        decline("byte array literal with a ByteArray type that is not a known Lean release's");
    }
    return false;
  }
  E mk = S.get_app_fn(c);
  if (S.tag(mk) != T_CONST) return false;
  const Decl* mk_info = get(S.const_name(mk));
  if (mk_info->kind != DK_CTOR) return false;
  if (mk_info->n1 != sname) return false;
  u32 nparams = mk_info->n3;
  u32 nargs = S.get_app_num_args(c);
  if ((u64)nparams + idx < nargs) {
    // argument number nparams + idx, counting from the first
    u32 skip = nargs - (nparams + idx) - 1;
    E it = c;
    while (skip--) it = S.app_fn(it);
    *out = S.app_arg(it);
    return true;
  }
  return false;
}

bool RK::reduce_proj(E e, bool cheap_rec, bool cheap_proj, E* out) {
  u32 idx = S.n[e].b;
  if (idx == 0xFFFFFFFFu) return false;
  E c;
  if (cheap_proj) c = whnf_core(S.n[e].c, cheap_rec, cheap_proj);
  else c = whnf(S.n[e].c);
  return reduce_proj_core(c, S.n[e].a, idx, out);
}

// ---------------------------------------------------------------------------
// Weak head normal form.

// A tower of (fun x : Nat => f (f x)) doubles the offset at each
// layer if the bottom function is a translation. Inspect each lambda,
// then expose Nat.add on a fresh variable. Evaluating f at zero alone
// would give no information about its value on other arguments.
E RK::nat_translation(E fn, E arg) {
  CHECK_STACK();
  if (S.has_fvar(fn) || S.has_loose_bvars(fn) || S.has_fvar(arg)) return NONE;
  u32 depth = 1;
  E var = S.mk_bvar(0);
  for (;;) {
    E lam = whnf_core(fn);
    if (S.tag(lam) != T_LAM || S.bind_dom(lam) != C_(Nat)) return NONE;
    E body = S.bind_body(lam);
    if (!S.is_app(body)) return NONE;
    E inner = S.app_arg(body);
    if (S.is_app(inner) && S.app_arg(inner) == var && S.app_fn(inner) == S.app_fn(body)) {
      fn = S.app_fn(body);
      if (S.has_loose_bvars(fn) || ++depth >= 64) return NONE;
      continue;
    }
    E x = S.new_local(WK.a, C_(Nat));
    E term = S.instantiate1(body, x);
    for (u32 i = 0; i < 8; i++) {
      E v = whnf_core(term);
      if (S.is_app(v) && S.is_app(S.app_fn(v)) && S.app_fn(S.app_fn(v)) == C_(Nat_add)) {
        if (S.app_arg(S.app_fn(v)) != x || S.has_fvar(S.app_arg(v))) return NONE;
        E k = whnf(S.app_arg(v));
        if (!S.is_nat_lit(k) || !S.nat_is_small(k) || S.nat_small(k) > (~0ull >> depth)) return NONE;
        // For a literal k, adding k twice and adding 2*k both
        // unfold to the same sequence of Nat.succ constructors.
        return S.mk_app(S.mk_app(C_(Nat_add), arg), S.mk_nat_u64(S.nat_small(k) << depth));
      }
      if (!unfold_definition(v, &term)) break;
    }
    return NONE;
  }
}

// The arguments are in reverse order on stk, starting at base.
// Substitute as many as there are leading lambdas and apply the rest.
E RK::beta(E f, u32 base, bool cheap) {
  const u32 nargs = stk.n - base;
  DCHECK(nargs && S.tag(f) == T_LAM);
  u32 m = 1;
  while (m < nargs && S.tag(S.bind_body(f)) == T_LAM) {
    f = S.bind_body(f);
    m++;
  }
  E body = S.bind_body(f);
  E b = NONE;
  if (m == nargs && m >= 2 && !cheap && cur_task != NONE && !cur_is_block &&
      P.op(OP_ADD) && S.is_app(body) && S.tag(S.app_fn(body)) == T_BVAR && S.bind_dom(f) == C_(Nat)) {
    u32 i = S.n[S.app_fn(body)].a;
    E inner = S.app_arg(body);
    if (i && i < m && S.is_app(inner) && S.app_fn(inner) == S.app_fn(body) && S.app_arg(inner) == S.mk_bvar(0))
      b = nat_translation(stk[base + i], stk[base]);
  }
  if (b == NONE) b = S.instantiate(body, stk.d + base + (nargs - m), m);
  return S.mk_rev_app(b, stk.d + base, nargs - m);
}

E RK::whnf_core_cached(E e, bool cheap_rec, bool cheap_proj, bool update_cache) {
  CHECK_STACK();
  tick();
  switch (S.tag(e)) {
    case T_BVAR: case T_SORT: case T_PI: case T_CONST: case T_LAM:
    case T_NAT: case T_STR: case T_BYTES:
      return e;
    case T_MDATA:
      return whnf_core_cached(S.n[e].a, cheap_rec, cheap_proj, update_cache);
    case T_FVAR:
      if (S.local(e).value != NONE) break;
      return e;
    default: break;
  }
  u64 k = S.key(e);
  if (u32* hit = c_whnf_core.find(k)) return *hit;
  E r;
  switch (S.tag(e)) {
    case T_FVAR:
      // zeta
      return whnf_core(S.local(e).value, cheap_rec, cheap_proj);
    case T_PROJ: {
      E m;
      if (reduce_proj(e, cheap_rec, cheap_proj, &m)) r = whnf_core_cached(m, cheap_rec, cheap_proj, true);
      else r = e;
      break;
    }
    case T_APP: {
      u32 base = stk.n;
      E f0 = S.get_app_rev_args(e, stk);
      u32 nargs = stk.n - base;
      E f = whnf_core(f0, cheap_rec, cheap_proj);
      if (S.tag(f) == T_LAM) {
        E app = beta(f, base, cheap_rec || cheap_proj);
        stk.n = base;
        r = whnf_core_cached(app, cheap_rec, cheap_proj, false);
      } else if (S.eq(f, f0)) {
        stk.n = base;
        E red;
        if (reduce_recursor(e, cheap_rec, cheap_proj, &red)) {
          // iota and quotient steps
          return whnf_core_cached(red, cheap_rec, cheap_proj, false);
        }
        return e;
      } else {
        E app = S.mk_rev_app(f, stk.d + base, nargs);
        stk.n = base;
        r = whnf_core_cached(app, cheap_rec, cheap_proj, false);
      }
      break;
    }
    case T_LET:
      r = whnf_core_cached(S.instantiate1(S.n[e].c, S.n[e].b), cheap_rec, cheap_proj, false);
      break;
    default: bug(__FILE__, __LINE__, "whnf_core");
  }
  if (update_cache && !cheap_rec && !cheap_proj) {
    bool found;
    u32* slot = c_whnf_core.slot(k, &found);
    if (!found) *slot = r;
  }
  return r;
}

const Decl* RK::is_delta(E e) {
  E f = S.get_app_fn(e);
  if (S.tag(f) == T_CONST) {
    const Decl* info = find(S.const_name(f));
    // Lean 4.37 unfolds theorems as well.
    const bool has_value = info && (info->kind == DK_DEF || (info->kind == DK_THM && format < 32));
    if (has_value && S.const_lvls(f)[0] == info->nlp) return info;
  }
  return nullptr;
}

bool RK::unfold_definition_core(E e, E* out) {
  if (S.tag(e) != T_CONST) return false;
  const Decl* d = is_delta(e);
  if (!d) return false;
  u32 len = S.const_lvls(e)[0];
  if (len > 0) {
    u64 k = S.key(e);
    if (u32* hit = c_unfold.find(k)) {
      *out = *hit;
      return true;
    }
    Lv tmp[8];
    Vec<Lv> big;
    Lv* lv = tmp;
    if (len > 8) {
      big.resize(len);
      lv = big.d;
    }
    for (u32 i = 0; i < len; i++) lv[i] = S.const_lvls(e)[1 + i];
    E result = instantiate_value_lparams(d, lv, len);
    bool found;
    u32* slot = c_unfold.slot(k, &found);
    if (!found) *slot = result;
    *out = result;
    return true;
  }
  // After unfolding a definition that starts with lets, the next
  // reduction substitutes each of them. Give the values to the body
  // together, without importing and rebuilding the chain of let nodes.
  // The definition itself is still checked in full in its own record.
  if (d->task != LOCAL_TASK && cur_task != NONE && !cur_is_block && node_tag(G.nodes[d->value].w) == T_LET) {
    const u32 key = S.key(e);
    if (u32* hit = c_unfold.find(key)) {
      *out = *hit;
      return true;
    }
    const u32 base = stk.n;
    u32 row = d->value;
    do {
      tick();
      const Row& let = G.nodes[row];
      const E val = S.import(let.b);
      stk.push(stk.n == base ? val : S.instantiate_rev(val, stk.d + base, stk.n - base));
      row = let.c;
    } while (node_tag(G.nodes[row].w) == T_LET);
    *out = S.instantiate_rev(S.import(row), stk.d + base, stk.n - base);
    stk.n = base;
    c_unfold.put(key, *out);
    return true;
  }
  *out = instantiate_value_lparams(d, nullptr, 0);
  return true;
}

bool RK::unfold_definition(E e, E* out, bool cheap) {
  if (S.tag(e) == T_APP) {
    E f0 = S.get_app_fn(e);
    E f;
    if (!unfold_definition_core(f0, &f)) return false;
    u32 base = stk.n;
    S.get_app_rev_args(e, stk);
    // Each caller next takes weak head normal form. Consume leading
    // lambdas here instead of building and then splitting the application.
    *out = S.tag(f) == T_LAM ? beta(f, base, cheap) : S.mk_rev_app(f, stk.d + base, stk.n - base);
    stk.n = base;
    return true;
  }
  return unfold_definition_core(e, out);
}

// ---------------------------------------------------------------------------
// Natural number literals.

bool RK::is_nat_lit_ext(E e) { return S.tag(e) == T_NAT || S.eq(e, C_(Nat_zero)); }

// The value of a literal or of `Nat.zero`.
static const BN* nat_val(RStore& S, E e) {
  if (S.tag(e) != T_NAT) return bn_from_u64(S.arena, 0);
  return S.nat_value(e, S.arena);
}

bool RK::reduce_nat(E e, E* out) {
  if (!P.nat_ok) return false;
  u32 nargs = S.get_app_num_args(e);
  if (nargs == 1) {
    E f = S.app_fn(e);
    if (S.tag(f) != T_CONST || S.const_lvls(f)[0] != 0) return false;
    u32 fname = S.const_name(f);
    if (fname == WK.ByteArray_size) {
      if (!P.ba_size) return false;
      E arg = whnf(S.app_arg(e));
      if (S.tag(arg) != T_BYTES) return false;
      *out = S.mk_nat_u64(S.str_value(arg)->len);
      return true;
    }
    if (fname == WK.Nat_succ) {
      E arg = whnf(S.app_arg(e));
      if (!is_nat_lit_ext(arg)) return false;
      if (S.tag(arg) != T_NAT) {
        *out = S.mk_nat_u64(1);
        return true;
      }
      if (S.nat_is_small(arg) && S.nat_small(arg) != ~0ull) {
        *out = S.mk_nat_u64(S.nat_small(arg) + 1);
        return true;
      }
      const BN* v = bn_succ(S.arena, S.nat_value(arg, S.arena));
      if (nat_size_in_bytes(v) > NAT_MAX_SIZE) kfail("numeral too large");
      *out = S.mk_nat(v);
      return true;
    }
    return false;
  }
  if (nargs != 2) return false;
  E f = S.app_fn(S.app_fn(e));
  if (S.tag(f) != T_CONST) return false;
  if (S.const_lvls(f)[0] != 0) return false;
  u32 fname = S.const_name(f);
  enum { ADD, SUB, MUL, POW, GCD, MOD, DIV, BEQ, BLE, LAND, LOR, XOR, SHL, SHR, GET } op;
  if (fname == WK.Nat_add) op = ADD;
  else if (fname == WK.Nat_sub) op = SUB;
  else if (fname == WK.Nat_mul) op = MUL;
  else if (fname == WK.Nat_pow) op = POW;
  else if (fname == WK.Nat_gcd) op = GCD;
  else if (fname == WK.Nat_mod) op = MOD;
  else if (fname == WK.Nat_div) op = DIV;
  else if (fname == WK.Nat_beq) op = BEQ;
  else if (fname == WK.Nat_ble) op = BLE;
  else if (fname == WK.Nat_land) op = LAND;
  else if (fname == WK.Nat_lor) op = LOR;
  else if (fname == WK.Nat_xor) op = XOR;
  else if (fname == WK.Nat_shiftLeft) op = SHL;
  else if (fname == WK.Nat_shiftRight) op = SHR;
  else if (fname == WK.ByteArray_getAsNat) op = GET;
  else return false;
  // Only the operations this export's prelude has been seen to define as Lean does.
  if (op == GET ? !P.ba_get : !P.op((u32)op)) return false;

  E arg1 = whnf(S.app_arg(S.app_fn(e)));
  if (op == GET) {
    if (S.tag(arg1) != T_BYTES) return false;
    E arg2 = whnf(S.app_arg(e));
    if (!is_nat_lit_ext(arg2)) return false;
    const Str* ba = S.str_value(arg1);
    // The index can be the constant Nat.zero as well as a numeral.
    const u64 i = S.tag(arg2) != T_NAT ? 0 : S.nat_is_small(arg2) ? S.nat_small(arg2) : ~0ull;
    *out = S.mk_nat_u64(i < ba->len ? ba->s[i] : 0);
    return true;
  }
  if (!is_nat_lit_ext(arg1)) return false;
  E arg2 = whnf(S.app_arg(e));
  if (!is_nat_lit_ext(arg2)) return false;

  // Both below 2^64: most of what a proof ever computes.
  bool small1 = S.tag(arg1) != T_NAT || S.nat_is_small(arg1);
  bool small2 = S.tag(arg2) != T_NAT || S.nat_is_small(arg2);
  if (small1 && small2) {
    u64 a = S.tag(arg1) == T_NAT ? S.nat_small(arg1) : 0;
    u64 b = S.tag(arg2) == T_NAT ? S.nat_small(arg2) : 0;
    switch (op) {
      case ADD: {
        u64 r;
        if (!__builtin_add_overflow(a, b, &r)) { *out = S.mk_nat_u64(r); return true; }
        break;
      }
      case SUB: *out = S.mk_nat_u64(a > b ? a - b : 0); return true;
      case MUL: {
        u64 r;
        if (!__builtin_mul_overflow(a, b, &r)) { *out = S.mk_nat_u64(r); return true; }
        break;
      }
      case MOD: *out = S.mk_nat_u64(b == 0 ? a : a % b); return true;
      case DIV: *out = S.mk_nat_u64(b == 0 ? 0 : a / b); return true;
      case BEQ: *out = a == b ? C_(Bool_true) : C_(Bool_false); return true;
      case BLE: *out = a <= b ? C_(Bool_true) : C_(Bool_false); return true;
      case LAND: *out = S.mk_nat_u64(a & b); return true;
      case LOR: *out = S.mk_nat_u64(a | b); return true;
      case XOR: *out = S.mk_nat_u64(a ^ b); return true;
      case SHR: *out = S.mk_nat_u64(b >= 64 ? 0 : a >> b); return true;
      case GCD: {
        while (b) {
          u64 t = a % b;
          a = b;
          b = t;
        }
        *out = S.mk_nat_u64(a);
        return true;
      }
      default: break;
    }
  }

  Arena::Mark mark = S.arena.mark();
  u32 lits_before = S.lits.n;
  const BN* v1 = nat_val(S, arg1);
  const BN* v2 = nat_val(S, arg2);
  const BN* r = nullptr;
  switch (op) {
    case ADD: r = bn_add(S.arena, v1, v2); break;
    case SUB: r = bn_sub(S.arena, v1, v2); break;
    case MUL: r = bn_mul(S.arena, v1, v2); break;
    case POW: {
      if (!bn_fits_u64(v2) || bn_low(v2) > 0xFFFFFFFFull) kfail("exponent does not fit 32 bits");
      u64 k = bn_low(v2);
      bool base_gt_1 = !(bn_fits_u64(v1) && bn_low(v1) <= 1);
      if (base_gt_1 && k != 0 && nat_size_in_bytes(v1) > NAT_MAX_SIZE / k) kfail("numeral too large");
      r = bn_pow(S.arena, v1, k);
      break;
    }
    case GCD: r = bn_gcd(S.arena, v1, v2); break;
    case MOD: r = bn_mod(S.arena, v1, v2); break;
    case DIV: r = bn_div(S.arena, v1, v2); break;
    case BEQ:
      S.arena.release_to(mark);
      *out = bn_eq(v1, v2) ? C_(Bool_true) : C_(Bool_false);
      return true;
    case BLE: {
      bool le = bn_cmp(v1, v2) <= 0;
      S.arena.release_to(mark);
      *out = le ? C_(Bool_true) : C_(Bool_false);
      return true;
    }
    case LAND: r = bn_and(S.arena, v1, v2); break;
    case LOR: r = bn_or(S.arena, v1, v2); break;
    case XOR: r = bn_xor(S.arena, v1, v2); break;
    case SHL: {
      if (bn_is_zero(v1)) {
        r = v1;
        break;
      }
      if (!bn_fits_u64(v2) || bn_low(v2) > 0xFFFFFFFFull) kfail("shift does not fit 32 bits");
      u64 k = bn_low(v2);
      if (nat_size_in_bytes(v1) + k / 8 + 1 > NAT_MAX_SIZE) kfail("numeral too large");
      r = bn_shl(S.arena, v1, k);
      break;
    }
    case SHR:
      if (!bn_fits_u64(v2)) r = bn_from_u64(S.arena, 0);
      else r = bn_shr(S.arena, v1, bn_low(v2));
      break;
    default: bug(__FILE__, __LINE__, "nat op");
  }
  if ((op == ADD || op == SUB || op == MUL) && nat_size_in_bytes(r) > NAT_MAX_SIZE) kfail("numeral too large");
  E lit = S.mk_nat(r);
  // The digits are kept only if this literal is new.
  if (S.lits.n == lits_before) S.arena.release_to(mark);
  *out = lit;
  return true;
}

// Leave the tail of a concat or set suspended. For List.get, walk only
// as far as the requested index and fall back on any neutral tail.
// The only lengths remembered here come from walking a list to nil or
// from changing an element in one already walked. A neutral tail and
// an out-of-bounds update have to follow their own definitions.
bool RK::reduce_length(E e, E* out) {
  const E raw = S.app_arg(e);
  if (sized_list != NONE && list_size && P.list_set != NONE) {
    E p = whnf_core(raw);
    if (S.get_app_num_args(p) == 2 && unfold_definition(p, &p)) p = whnf_core(p);
    E h = S.get_app_fn(p);
    if (S.is_const(h, P.list_set) && S.const_lvls(h)[0] == 1 && S.get_app_num_args(p) == 4 &&
        S.app_arg(S.app_fn(S.app_fn(p))) == sized_list && find(P.list_set)) {
      const u64 n = list_size;  // the index may compute another length
      E i = whnf(S.app_arg(S.app_fn(p)));
      if (S.is_nat_lit(i) && S.nat_is_small(i) && S.nat_small(i) < n) {
        sized_list = raw;
        list_size = n;
        *out = S.mk_nat_u64(n);
        return true;
      }
    }
  }
  E xs = raw;
  for (u64 n = 0;; n++) {
    tick();
    E list = whnf(xs);
    E h = S.get_app_fn(list);
    if (S.is_const(h, WK.List_nil) && S.const_lvls(h)[0] == 1 && S.get_app_num_args(list) == 1) {
      sized_list = raw;
      list_size = n;
      *out = S.mk_nat_u64(n);
      return true;
    }
    if (!S.is_const(h, WK.List_cons) || S.const_lvls(h)[0] != 1 || S.get_app_num_args(list) != 3) {
      if (!n) return false;
      E r = S.mk_app(S.app_fn(e), xs);
      while (n--) r = S.mk_app(C_(Nat_succ), r);
      *out = r;
      return true;
    }
    xs = S.app_arg(list);
  }
}

bool RK::reduce_list(E e, E* out) {
  if (!S.is_app(e) || cur_task == NONE || cur_is_block) return false;
  E f = S.get_app_fn(e);
  if (S.tag(f) != T_CONST) return false;
  u32 name = S.const_name(f);
  if (!P.list_op(name)) return false;
  u32 arity = P.list_arity(name);
  if (S.const_lvls(f)[0] != 1 || S.get_app_num_args(e) != arity || !find(name)) return false;
  if (name == P.list_length) return reduce_length(e, out);
  E call = arity == 3 ? S.app_fn(e) : S.app_fn(S.app_fn(e));
  E fa = S.app_fn(call);
  if (name == P.list_concat) {
    // A chain of calls to this same List.concat at this type. A projection
    // such as Array.toList may sit between calls. Try one unfolding.
    auto link = [&](E p) { return S.is_app(p) && S.is_app(S.app_fn(p)) && S.app_fn(S.app_fn(p)) == fa; };
    const u32 base = stk.n;
    E xs;
    for (;;) {
      tick();
      stk.push(S.app_arg(e));
      xs = S.app_arg(S.app_fn(e));
      E p = whnf_core(xs);
      if (!link(p)) {
        if (S.get_app_num_args(p) != 2 || !unfold_definition(p, &p)) break;
        p = whnf_core(p);
        if (!link(p)) break;
      }
      e = p;
    }
    xs = whnf(xs);
    E ctor = S.get_app_fn(xs);
    if (S.is_const(ctor, WK.List_nil) && S.const_lvls(ctor)[0] == 1 && S.get_app_num_args(xs) == 1) {
      Lv u = S.const_lvls(f)[1];
      E cons = S.mk_app(S.mk_const(WK.List_cons, &u, 1), S.app_arg(fa));
      // The last element appended is the first one to put on the empty tail.
      for (u32 i = base; i < stk.n; i++) xs = S.mk_app(S.mk_app(cons, stk[i]), xs);
      stk.n = base;
      *out = xs;
      return true;
    }
    if (S.is_const(ctor, WK.List_cons) && S.const_lvls(ctor)[0] == 1 && S.get_app_num_args(xs) == 3) {
      E tail = S.app_arg(xs);
      while (stk.n > base) tail = S.mk_app(S.mk_app(fa, tail), stk.pop());
      *out = S.mk_app(S.app_fn(xs), tail);
      return true;
    }
    stk.n = base;
    return false;
  }
  E xs = whnf(S.app_arg(call));
  if (!S.is_app(xs)) return false;
  E ctor = S.get_app_fn(xs);
  if (S.tag(ctor) != T_CONST || S.const_lvls(ctor)[0] != 1) return false;
  if (!S.is_const(ctor, WK.List_cons) || S.get_app_num_args(xs) != 3) return false;
  E tail = S.app_arg(xs);
  E i;
  if (name == P.list_get_fin) {
    E fin = whnf(S.app_arg(e));
    if (S.get_app_num_args(fin) != 3 || !S.is_const(S.get_app_fn(fin), P.fin_mk)) return false;
    i = whnf(S.app_arg(S.app_fn(fin)));
  } else i = whnf(S.app_arg(S.app_fn(e)));
  if (!is_nat_lit_ext(i) || (S.is_nat_lit(i) && !S.nat_is_small(i))) return false;
  u64 n = S.is_nat_lit(i) ? S.nat_small(i) : 0;
  if (name == P.list_get_fin || name == P.list_get_d) {
    while (n) {
      tick();
      xs = whnf(S.app_arg(xs));
      if (S.get_app_num_args(xs) != 3 || !S.is_const(S.get_app_fn(xs), WK.List_cons)) return false;
      n--;
    }
    *out = S.app_arg(S.app_fn(xs));
    return true;
  }
  E val = S.app_arg(e);
  if (!n) *out = S.mk_app(S.mk_app(S.app_fn(S.app_fn(xs)), val), tail);
  else {
    E rest = S.mk_app(S.mk_app(S.mk_app(fa, tail), S.mk_nat_u64(n - 1)), val);
    *out = S.mk_app(S.app_fn(xs), rest);
  }
  return true;
}

E RK::whnf(E e) {
  switch (S.tag(e)) {
    case T_BVAR: case T_SORT: case T_PI: case T_NAT: case T_STR: case T_BYTES:
      return e;
    case T_MDATA:
      return whnf(S.n[e].a);
    case T_FVAR:
      if (S.local(e).value != NONE) break;
      return e;
    default: break;
  }
  CHECK_STACK();
  u64 k = S.key(e);
  if (u32* hit = c_whnf.find(k)) return *hit;
  E t = e;
  for (;;) {
    tick();
    E t1 = whnf_core(t);
    E v;
    if (reduce_list(t1, &v)) {
      t = v;
      continue;
    }
    if (reduce_nat(t1, &v)) {
      bool found;
      u32* slot = c_whnf.slot(k, &found);
      if (!found) *slot = v;
      return v;
    }
    E next;
    if (unfold_definition(t1, &next)) {
      t = next;
    } else {
      bool found;
      u32* slot = c_whnf.slot(k, &found);
      if (!found) *slot = t1;
      return t1;
    }
  }
}

// ---------------------------------------------------------------------------
// Definitional equality.

bool RK::is_def_eq_binding(E t, E s) {
  u32 k = S.tag(t);
  u32 base = stk.n;
  do {
    E var_s_type = NONE;
    if (!S.eq(S.bind_dom(t), S.bind_dom(s))) {
      var_s_type = S.instantiate_rev(S.bind_dom(s), stk.d + base, stk.n - base);
      E var_t_type = S.instantiate_rev(S.bind_dom(t), stk.d + base, stk.n - base);
      if (!is_def_eq(var_t_type, var_s_type)) {
        stk.n = base;
        return false;
      }
    }
    if (S.has_loose_bvars(S.bind_body(t)) || S.has_loose_bvars(S.bind_body(s))) {
      // the variable is used
      if (var_s_type == NONE) var_s_type = S.instantiate_rev(S.bind_dom(s), stk.d + base, stk.n - base);
      E fv = S.new_local(S.bind_ni(s), var_s_type);
      stk.push(fv);
    } else {
      E dc = C_(dontcare);
      stk.push(dc);
    }
    t = S.bind_body(t);
    s = S.bind_body(s);
  } while (S.tag(t) == k && S.tag(s) == k);
  E a = S.instantiate_rev(t, stk.d + base, stk.n - base);
  E b = S.instantiate_rev(s, stk.d + base, stk.n - base);
  stk.n = base;
  return is_def_eq(a, b);
}

bool RK::is_def_eq_levels(const u32* l1, const u32* l2) {
  if (l1[0] != l2[0]) {
    // Lean compares pairwise and fails at the end of the shorter list.
    u32 m = l1[0] < l2[0] ? l1[0] : l2[0];
    for (u32 i = 0; i < m; i++) {
      if (!S.lv.is_equiv(l1[1 + i], l2[1 + i])) return false;
    }
    return false;
  }
  for (u32 i = 0; i < l1[0]; i++) {
    if (!S.lv.is_equiv(l1[1 + i], l2[1 + i])) return false;
  }
  return true;
}

static FORCE_INLINE bool is_lit_tag(u32 t) { return t == T_NAT || t == T_STR || t == T_BYTES; }

LBool RK::quick_is_def_eq(E t, E s) {
  if (S.eq(t, s) || succeeded_before(t, s)) return L_TRUE;
  u32 tt = S.tag(t), ts = S.tag(s);
  if (tt == ts) {
    switch (tt) {
      case T_LAM: case T_PI: return is_def_eq_binding(t, s) ? L_TRUE : L_FALSE;
      case T_SORT: return S.lv.is_equiv(S.sort_level(t), S.sort_level(s)) ? L_TRUE : L_FALSE;
      case T_MDATA: return is_def_eq(S.n[t].a, S.n[s].a) ? L_TRUE : L_FALSE;
      case T_NAT: case T_STR: case T_BYTES: return L_FALSE;   // equal literals have equal ids
      default: break;
    }
  } else if (is_lit_tag(tt) && is_lit_tag(ts)) {
    return L_FALSE;   // literals of different kinds
  }
  return L_UNDEF;
}

bool RK::is_def_eq_args(E t, E s) {
  while (S.tag(t) == T_APP && S.tag(s) == T_APP) {
    if (!is_def_eq(S.app_arg(t), S.app_arg(s))) return false;
    t = S.app_fn(t);
    s = S.app_fn(s);
  }
  return S.tag(t) != T_APP && S.tag(s) != T_APP;
}

bool RK::eta_expand_iota_reduce_recursor(E s, E* out) {
  E s_fn = S.get_app_fn(s);
  if (S.tag(s_fn) != T_CONST) return false;
  const Decl* s_info = get(S.const_name(s_fn));
  if (s_info->kind != DK_REC) return false;
  u32 nargs = S.get_app_num_args(s);
  u32 major_idx = s_info->n1 + s_info->n3 + s_info->n4 + s_info->n2;
  if (nargs > major_idx) return false;
  if (!(s_info->flags & RF_K)) {
    u32 mi = major_induct(s_info);
    if (mi == NONE) kfail("recursor type has no major premise");
    if (!has_eta(mi)) return false;
  }
  u32 n_exps = major_idx + 1 - nargs;
  E s_type = whnf(infer(s));
  u32 base = stk.n;
  for (u32 i = 0; i < n_exps; i++) {
    if (S.tag(s_type) != T_PI) {
      stk.n = base;
      return false;
    }
    E fvar = S.new_local(S.bind_ni(s_type), S.bind_dom(s_type));
    stk.push(fvar);
    s_type = whnf(S.instantiate1(S.bind_body(s_type), fvar));
  }
  E app = S.mk_app_n(s, stk.d + base, n_exps);
  E r;
  if (inductive_reduce_rec(app, false, false, &r)) {
    *out = S.mk_binding(true, stk.d + base, n_exps, r);
    stk.n = base;
    return true;
  }
  stk.n = base;
  return false;
}

// (fun x : A => B) =?= s, by eta-expanding s
bool RK::try_eta_expansion_core(E t, E s) {
  if (S.tag(t) == T_LAM && S.tag(s) != T_LAM) {
    E s_type = whnf(infer(s));
    if (S.tag(s_type) != T_PI) return false;
    E new_s = S.mk_lam(S.bind_ni(s_type), S.bind_dom(s_type), S.mk_app(s, S.mk_bvar(0)));
    return is_def_eq(t, new_s);
  }
  if (format >= 32) {
    E new_s;
    if (eta_expand_iota_reduce_recursor(s, &new_s)) return is_def_eq(t, new_s);
  }
  return false;
}

// s is `mk t.1 ... t.n`
bool RK::try_eta_struct_core(E t, E s) {
  E sf = S.get_app_fn(s);
  if (S.tag(sf) != T_CONST) return false;
  const Decl* sf_info = get(S.const_name(sf));
  if (sf_info->kind != DK_CTOR) return false;
  u32 induct = sf_info->n1;
  if (!has_eta(induct)) return false;
  E t_type = infer(t);
  E s_type = infer(s);
  if (!is_def_eq(t_type, s_type)) return false;
  u32 num_ctor_args = sf_info->n3 + sf_info->n4;
  u32 base = stk.n;
  if (S.get_app_num_args(s) < num_ctor_args) {
    // s is a constructor application, so its type is already a telescope.
    while (S.tag(s_type) == T_PI) {
      E x = S.new_local(S.bind_ni(s_type), S.bind_dom(s_type));
      stk.push(x);
      s_type = S.instantiate1(S.bind_body(s_type), x);
    }
    t = S.mk_app_n(t, stk.d + base, stk.n - base);
    s = S.mk_app_n(s, stk.d + base, stk.n - base);
    stk.n = base;
  }
  S.get_app_args(s, stk);
  u32 ns = stk.n - base;
  for (u32 i = sf_info->n3; i < ns; i++) {
    E proj = S.mk_proj(induct, i - sf_info->n3, t);
    if (!is_def_eq(proj, stk[base + i])) {
      stk.n = base;
      return false;
    }
  }
  stk.n = base;
  return true;
}

bool RK::is_def_eq_app(E t, E s) {
  if (S.tag(t) != T_APP || S.tag(s) != T_APP) return false;
  u32 base = stk.n;
  E t_fn = S.get_app_args(t, stk);
  u32 nt = stk.n - base;
  u32 sbase = stk.n;
  E s_fn = S.get_app_args(s, stk);
  u32 ns = stk.n - sbase;
  bool ok = false;
  if (is_def_eq(t_fn, s_fn) && nt == ns) {
    u32 i = 0;
    for (; i < nt; i++) {
      if (!is_def_eq(stk[base + i], stk[sbase + i])) break;
    }
    ok = i == nt;
  }
  stk.n = base;
  return ok;
}

LBool RK::is_def_eq_proof_irrel(E t, E s) {
  E t_type = infer(t);
  if (!is_prop(t_type)) return L_UNDEF;
  E s_type = infer(s);
  return is_def_eq(t_type, s_type) ? L_TRUE : L_FALSE;
}

static FORCE_INLINE u64 pair_key(u32 a, u32 b) {
  return a < b ? ((u64)a << 32) | b : ((u64)b << 32) | a;
}

bool RK::failed_before(E t, E s) { return c_failure.has(pair_key(S.key(t), S.key(s))); }
void RK::cache_failure(E t, E s) { c_failure.put(pair_key(S.key(t), S.key(s)), 1); }
bool RK::succeeded_before(E t, E s) {
  if (!c_success.count) return false;
  return c_success.has(pair_key(S.key(t), S.key(s)));
}
void RK::cache_success(E t, E s) { c_success.put(pair_key(S.key(t), S.key(s)), 1); }

bool RK::try_unfold_proj_app(E e, E* out) {
  E f = S.get_app_fn(e);
  if (S.tag(f) == T_PROJ) {
    E e_new = whnf_core(e);
    if (!S.eq(e_new, e)) {
      *out = e_new;
      return true;
    }
  }
  return false;
}

// Lean's compare(reducibility_hints): negative unfolds the first, positive the second.
static int compare_hints(const Decl* a, const Decl* b) {
  if (a->hint == b->hint) {
    if (a->hint == HINT_REGULAR) {
      if (a->height == b->height) return 0;
      return a->height > b->height ? -1 : 1;
    }
    return 0;
  }
  if (a->hint == HINT_OPAQUE) return 1;
  if (b->hint == HINT_OPAQUE) return -1;
  if (a->hint == HINT_ABBREV) return -1;
  return 1;
}

RK::Status RK::lazy_delta_reduction_step(E& t_n, E& s_n) {
  const Decl* d_t = is_delta(t_n);
  const Decl* d_s = is_delta(s_n);
  if (!d_t && !d_s) return ST_UNKNOWN;
  // The first beta step follows the same cheap projection policy as
  // the rest of this reduction.
  auto step = [&](E e) {
    E u;
    if (UNLIKELY(!unfold_definition(e, &u, true))) decline("definition unavailable during reduction");
    return whnf_core(u, false, true);
  };
  if (d_t && !d_s) {
    // If s_n is a projection application, unfold that instead.
    E s_new;
    if (try_unfold_proj_app(s_n, &s_new)) {
      s_n = s_new;
    } else {
      t_n = step(t_n);
    }
  } else if (!d_t && d_s) {
    E t_new;
    if (try_unfold_proj_app(t_n, &t_new)) {
      t_n = t_new;
    } else {
      s_n = step(s_n);
    }
  } else {
    int c = compare_hints(d_t, d_s);
    if (c < 0) {
      t_n = step(t_n);
    } else if (c > 0) {
      s_n = step(s_n);
    } else {
      if (S.tag(t_n) == T_APP && S.tag(s_n) == T_APP && d_t == d_s && d_t->hint == HINT_REGULAR) {
        // Same head: equal arguments settle it without unfolding.
        if (!failed_before(t_n, s_n)) {
          if (is_def_eq_levels(S.const_lvls(S.get_app_fn(t_n)), S.const_lvls(S.get_app_fn(s_n))) &&
              is_def_eq_args(t_n, s_n)) {
            return ST_EQUAL;
          } else {
            cache_failure(t_n, s_n);
          }
        }
      }
      t_n = step(t_n);
      s_n = step(s_n);
    }
  }
  switch (quick_is_def_eq(t_n, s_n)) {
    case L_TRUE: return ST_EQUAL;
    case L_FALSE: return ST_DIFF;
    default: return ST_CONTINUE;
  }
}

bool RK::is_nat_zero(E t) {
  return S.eq(t, C_(Nat_zero)) || (S.tag(t) == T_NAT && S.nat_is_small(t) && S.nat_small(t) == 0);
}

bool RK::is_nat_succ(E t, E* pred) {
  if (S.tag(t) == T_NAT) {
    if (S.nat_is_small(t)) {
      u64 v = S.nat_small(t);
      if (v != 0) {
        *pred = S.mk_nat_u64(v - 1);
        return true;
      }
    } else {
      *pred = S.mk_nat(bn_pred(S.arena, S.nat_big(t)));
      return true;
    }
  }
  if (S.tag(t) == T_APP && S.eq(S.app_fn(t), C_(Nat_succ))) {
    *pred = S.app_arg(t);
    return true;
  }
  return false;
}

LBool RK::is_def_eq_offset(E t, E s) {
  if (!P.nat_ok) return L_UNDEF;
  if (is_nat_zero(t) && is_nat_zero(s)) return L_TRUE;
  E pred_t, pred_s;
  bool has_t = is_nat_succ(t, &pred_t);
  bool has_s = is_nat_succ(s, &pred_s);
  if (has_t && has_s) return is_def_eq_core(pred_t, pred_s) ? L_TRUE : L_FALSE;
  return L_UNDEF;
}

LBool RK::lazy_delta_reduction(E& t_n, E& s_n) {
  for (;;) {
    tick();
    LBool r = is_def_eq_offset(t_n, s_n);
    if (r != L_UNDEF) return r;
    if ((!S.has_fvar(t_n) && !S.has_fvar(s_n)) || eager_reduce) {
      E v;
      if (reduce_nat(t_n, &v)) return is_def_eq_core(v, s_n) ? L_TRUE : L_FALSE;
      if (reduce_nat(s_n, &v)) return is_def_eq_core(t_n, v) ? L_TRUE : L_FALSE;
    }
    switch (lazy_delta_reduction_step(t_n, s_n)) {
      case ST_CONTINUE: break;
      case ST_UNKNOWN: return L_UNDEF;
      case ST_EQUAL: return L_TRUE;
      case ST_DIFF: return L_FALSE;
    }
  }
}

// t_n.idx =?= s_n.idx, unfolding the two structures lazily.
bool RK::lazy_delta_proj_reduction(E& t_n, E& s_n, u32 sname, u32 idx) {
  for (;;) {
    tick();
    switch (lazy_delta_reduction_step(t_n, s_n)) {
      case ST_CONTINUE: break;
      case ST_EQUAL: return true;
      case ST_UNKNOWN:
      case ST_DIFF: {
        if (idx != 0xFFFFFFFFu) {
          E t, s;
          if (reduce_proj_core(t_n, sname, idx, &t)) {
            if (reduce_proj_core(s_n, sname, idx, &s)) return is_def_eq_core(t, s);
          }
        }
        return is_def_eq_core(t_n, s_n);
      }
    }
  }
}

bool RK::is_unit_like(E t) {
  u64 k = S.key(t);
  if (u32* hit = c_unit_like.find(k)) return *hit != 0;
  bool r = is_unit_like_core(t);
  bool found;
  u32* slot = c_unit_like.slot(k, &found);
  if (!found) *slot = r ? 1 : 0;
  return r;
}

// A type `A1 -> ... -> An -> I As` where I is a structure with eta whose
// fields are all propositions or unit-like in turn.
bool RK::is_unit_like_core(E t) {
  E I = whnf(t);
  while (S.tag(I) == T_PI) {
    E x = S.new_local(S.bind_ni(I), S.bind_dom(I));
    I = whnf(S.instantiate1(S.bind_body(I), x));
  }
  u32 base = stk.n;
  I = S.get_app_args(I, stk);
  u32 nargs = stk.n - base;
  if (S.tag(I) != T_CONST) {
    stk.n = base;
    return false;
  }
  u32 I_name = S.const_name(I);
  if (!has_eta(I_name)) {
    stk.n = base;
    return false;
  }
  const Decl* I_info = get(I_name);
  const u32* ctors = I_info->ext + 1 + I_info->ext[0];
  if (ctors[0] == 0) kfail("structure without a constructor");
  const Decl* ctor = get(ctors[1]);
  if (ctor->kind != DK_CTOR) kfail("constructor expected");
  E ctor_ty = ci_type(ctor);
  {
    u32 nls = S.const_lvls(I)[0];
    if (nls != ctor->nlp) kfail("universe level count mismatch");
    Lv tmp[8];
    Vec<Lv> big;
    Lv* lv = tmp;
    if (nls > 8) {
      big.resize(nls);
      lv = big.d;
    }
    for (u32 i = 0; i < nls; i++) lv[i] = S.const_lvls(I)[1 + i];
    ctor_ty = S.instantiate_lparams(ctor_ty, ctor->lps, lv, nls);
  }
  for (u32 i = 0; i < nargs; i++) {
    if (S.tag(ctor_ty) != T_PI) kfail("constructor type lacks parameters");
    ctor_ty = S.bind_body(ctor_ty);
  }
  ctor_ty = S.instantiate_rev(ctor_ty, stk.d + base, nargs);
  stk.n = base;
  while (S.tag(ctor_ty) == T_PI) {
    E hd = S.bind_dom(ctor_ty);
    if (!is_prop(hd) && !is_unit_like(hd)) return false;
    E x = S.new_local(S.bind_ni(ctor_ty), hd);
    ctor_ty = whnf(S.instantiate1(S.bind_body(ctor_ty), x));
  }
  return true;
}

bool RK::is_def_eq_unit_like(E t, E s) {
  E t_type = whnf(infer(t));
  if (format < 32) {
    // Lean 4.37: a structure whose one constructor has no fields
    E I = S.get_app_fn(t_type);
    if (S.tag(I) != T_CONST || !has_eta(S.const_name(I))) return false;
    const Decl* I_info = get(S.const_name(I));
    const u32* ctors = I_info->ext + 1 + I_info->ext[0];
    if (ctors[0] == 0) kfail("structure without a constructor");
    const Decl* ctor = get(ctors[1]);
    if (ctor->kind != DK_CTOR) kfail("constructor expected");
    if (ctor->n4 != 0) return false;
    return is_def_eq_core(t_type, infer(s));
  }
  if (!is_unit_like(t_type)) return false;
  return is_def_eq_core(t_type, infer(s));
}

bool RK::is_def_eq_core(E t, E s) {
  CHECK_STACK();
  tick();
  LBool r = quick_is_def_eq(t, s);
  if (r != L_UNDEF) return r == L_TRUE;

  // Proofs by reflection: a closed t against Bool.true is evaluated outright.
  // Lean goes by the name alone. But a file may have its own Bool.true, a type
  // at that, and then Bool.true.{0} and Bool.true.{1} say different things.
  if ((!S.has_fvar(t) || eager_reduce) && S.is_const0(s, WK.Bool_true)) {
    if (S.is_const0(whnf(t), WK.Bool_true)) return true;
  }

  r = is_def_eq_proof_irrel(t, s);
  if (r != L_UNDEF) return r == L_TRUE;

  // No delta here, and projections reduce only by whnf_core.
  E t_n = whnf_core(t, false, true);
  E s_n = whnf_core(s, false, true);

  if (t_n != t || s_n != s) {
    r = quick_is_def_eq(t_n, s_n);
    if (r != L_UNDEF) return r == L_TRUE;
  }

  r = lazy_delta_reduction(t_n, s_n);
  if (r != L_UNDEF) return r == L_TRUE;

  if (S.tag(t_n) == T_CONST && S.tag(s_n) == T_CONST && S.const_name(t_n) == S.const_name(s_n) &&
      is_def_eq_levels(S.const_lvls(t_n), S.const_lvls(s_n)))
    return true;

  if (S.tag(t_n) == T_FVAR && S.tag(s_n) == T_FVAR && S.n[t_n].a == S.n[s_n].a) return true;

  if (S.tag(t_n) == T_PROJ && S.tag(s_n) == T_PROJ && S.n[t_n].a == S.n[s_n].a && S.n[t_n].b == S.n[s_n].b &&
      S.n[t_n].b != 0xFFFFFFFFu) {
    E t_c = S.n[t_n].c;
    E s_c = S.n[s_n].c;
    if (lazy_delta_proj_reduction(t_c, s_c, S.n[t_n].a, S.n[t_n].b)) return true;
  }

  // Again, now with whnf under projections.
  E t_n_n = whnf_core(t_n);
  E s_n_n = whnf_core(s_n);
  if (t_n_n != t_n || s_n_n != s_n) return is_def_eq_core(t_n_n, s_n_n);

  if (is_def_eq_app(t_n, s_n)) return true;
  if (try_eta_expansion_core(t_n, s_n) || try_eta_expansion_core(s_n, t_n)) return true;
  if (try_eta_struct_core(t_n, s_n) || try_eta_struct_core(s_n, t_n)) return true;
  if (format < 32 && P.str_expand) {
    // Lean 4.37: a string literal against `String.ofList l`
    r = try_string_lit_expansion_core(t_n, s_n);
    if (r == L_UNDEF) r = try_string_lit_expansion_core(s_n, t_n);
    if (r != L_UNDEF) return r == L_TRUE;
  }
  if (is_def_eq_unit_like(t_n, s_n)) return true;
  return false;
}

LBool RK::try_string_lit_expansion_core(E t, E s) {
  if (S.tag(t) == T_STR && S.tag(s) == T_APP && S.eq(S.app_fn(s), C_(String_ofList)))
    return is_def_eq_core(whnf(string_lit_to_constructor(t)), s) ? L_TRUE : L_FALSE;
  return L_UNDEF;
}

bool RK::is_def_eq(E t, E s) {
  // Only a completed comparison in a fixed environment can be reused.
  // c_failure records failed argument probes, which can still be equal
  // after unfolding. Keep those separate and preserve the argument order.
  bool memo = cur_task != NONE && !cur_is_block && !eager_reduce && !S.names_matter && S.is_app(t) && S.is_app(s);
  u64 k = ((u64)t << 32) | s;
  if (memo && c_unequal.has(k)) return false;
  bool r = is_def_eq_core(t, s);
  if (r) cache_success(t, s);
  else if (memo) c_unequal.put(k, 1);
  return r;
}
