// The fast kernel's reduction: weak head normal forms of values. The rules
// are Lean's (kernel/type_checker.cpp, inductive.h, quot.cpp), in the order
// the reference kernel applies them.
#include "fast.h"
#include "ref.h"

static const u64 NAT_MAX_SIZE = 128ull * 1024 * 1024;   // LEAN_NAT_MAX_SIZE's default
static FORCE_INLINE u64 nat_size_in_bytes(const BN* b) { return (u64)(b->n ? b->n : 1) * 8; }

// Fields a stored declaration claims are not trusted before its own check
// has passed: a count beyond this is given up rather than followed.
static const u32 MAX_FIELDS = 1u << 20;

#define WKV(id) wk(WKI_##id, WK.id)

// ---------------------------------------------------------------------------
// Literals as constructor applications.

V FK::nat_lit_to_ctor(V v) {
  if (nat_small(v)) {
    u64 x = nat_u64(v);
    if (x == 0) return WKV(Nat_zero);
    return mk_app1(WKV(Nat_succ), mk_nat(x - 1));
  }
  return mk_app1(WKV(Nat_succ), mk_nat_bn(bn_pred(arena, bigs[N[v].a])));
}

// Lean 4.37: `String.ofList [Char.ofNat c₁, ..]` for the code points of the literal.
V FK::string_lit_to_ctor(V v) {
  const Str* str = lit(v);
  Lv zero = L.zero;
  u32 l0 = mk_levels(&zero, 1);
  V char_t = WKV(Char);
  V cons = mk_app1(mk_const(WK.List_cons, l0), char_t);
  V r = mk_app1(mk_const(WK.List_nil, l0), char_t);
  V of_nat = WKV(Char_ofNat);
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
    V two[2] = {mk_app1(of_nat, mk_nat(c)), r};
    r = mk_app(cons, two, 2);
    i = j;
  }
  return mk_app1(WKV(String_ofList), r);
}

V FK::byte_array_lit_data(V v) {
  const Str* b = lit(v);
  Lv zero = L.zero;
  u32 l0 = mk_levels(&zero, 1);
  V uint8 = WKV(UInt8);
  V cons = mk_app1(mk_const(WK.List_cons, l0), uint8);
  V r = mk_app1(mk_const(WK.List_nil, l0), uint8);
  V of_nat = WKV(UInt8_ofNat);
  u32 i = b->len;
  while (i > 0) {
    i--;
    V two[2] = {mk_app1(of_nat, mk_nat(b->s[i])), r};
    r = mk_app(cons, two, 2);
  }
  V two[2] = {uint8, r};
  return mk_app(mk_const(WK.Array_mk, l0), two, 2);
}

// ---------------------------------------------------------------------------
// Recursors and projections.

// The inductive type of a recursor's major premise, read off its type.
u32 FK::major_induct(const Decl* rec) {
  if (u32* hit = c_major.find(rec->name)) return *hit;
  u32 t = rec->type;
  u64 major_idx = (u64)rec->n1 + rec->n3 + rec->n4 + rec->n2;
  u32 r = NONE;
  bool ok = true;
  for (u64 i = 0; i < major_idx; i++) {
    if (node_tag(G.nodes[t].w) != T_PI) {
      ok = false;
      break;
    }
    t = G.nodes[t].b;
  }
  if (ok && node_tag(G.nodes[t].w) == T_PI) {
    u32 h = G.nodes[t].a;
    while (node_tag(G.nodes[h].w) == T_APP) h = G.nodes[h].a;
    if (node_tag(G.nodes[h].w) == T_CONST) r = G.nodes[h].a;
  }
  c_major.put(rec->name, r);
  return r;
}

V FK::to_ctor_when_K(const Decl* induct, u32 nparams, V e) {
  V ty = infer(e, false);
  V app_type = whnf(ty);
  V I = head(app_type);
  if (tag(I) != V_CONST || N[I].a != induct->name) return e;
  // mk_nullary_cnstr
  const u32* ctors = induct->ext + 1 + induct->ext[0];
  if (ctors[0] == 0) return e;
  u32 na = nargs(app_type);
  if (na < nparams) return e;
  V c = mk_const(ctors[1], N[I].b);
  V new_app = nparams ? mk_app(c, A.d + N[app_type].b, nparams) : c;
  V new_type = infer(new_app, false);
  if (!def_eq(app_type, new_type)) {
    // "Not equal" for want of budget must not end up in what is known of e.
    if (spent()) throw ProbeOut{};
    return e;
  }
  return new_app;
}

V FK::to_ctor_when_structure(const Decl* induct, const Decl* rec, V e) {
  if (!(induct->flags & IF_ETA)) return e;
  {
    V fn = head(e);
    if (tag(fn) == V_CONST) {
      const Decl* c = decl_of(fn);
      if (c && c->kind == DK_CTOR) return e;
    }
  }
  V ty = infer(e, false);
  V e_type = whnf(ty);
  V I = head(e_type);
  if (!is_const(I, induct->name)) return e;
  if (format < 32) {
    // Lean 4.37: no eta for a proposition that is not a singleton. A recursor
    // with as many universe parameters as its first type eliminates into
    // Prop only.
    if (rec->ext[0] == 0) fast_fail("recursor without types");
    if (rec->nlp == get(rec->ext[1])->nlp) return e;
  }
  // expand_eta_struct
  const u32* ctors = induct->ext + 1 + induct->ext[0];
  if (ctors[0] == 0) return e;
  const Decl* ctor = get(ctors[1]);
  if (ctor->kind != DK_CTOR) fast_fail("constructor expected");
  u32 np = ctor->n3;
  if (nargs(e_type) < np) fast_fail("structure type lacks parameters");
  if (ctor->n4 > MAX_FIELDS) fast_fail("too many fields");
  u32 I_name = N[I].a;
  u32 I_list = N[I].b;
  u32 base = stk.n;
  for (u32 i = 0; i < np; i++) stk.push(arg(e_type, i));
  for (u32 i = 0; i < ctor->n4; i++) stk.push(mk_proj(I_name, i, e));
  V c = mk_const(ctors[1], I_list);
  V r = stk.n > base ? mk_app(c, stk.d + base, stk.n - base) : c;
  stk.n = base;
  return r;
}

bool FK::ind_reduce(V v, bool cheap_proj, V* out) {
  V rec_fn = N[v].a;
  const Decl* rec = decl_of(rec_fn);
  if (!rec || rec->kind != DK_REC) return false;
  const u32* rules = rec->ext + 1 + rec->ext[0];
  u32 nrules = rules[0];
  if (nrules == 0) return false;
  u32 induct_name = major_induct(rec);
  if (induct_name == NONE) return false;
  const Decl* induct = find(induct_name);
  if (!induct || induct->kind != DK_INDUCT) return false;
  if (format >= 32 && !(induct->flags & IF_LARGE_ELIM)) return false;
  u32 na = N[v].c;
  u64 major_idx64 = (u64)rec->n1 + rec->n3 + rec->n4 + rec->n2;
  if (major_idx64 >= na) return false;
  u32 major_idx = (u32)major_idx64;
  V major = arg(v, major_idx);
  if (rec->flags & RF_K) major = to_ctor_when_K(induct, rec->n1, major);
  if (!is_prop(infer(major, false))) major = whnf(major);
  if (tag(major) == V_NAT && P.nat_ok) {
    major = nat_lit_to_ctor(major);
  } else if (tag(major) == V_STR && format < 32) {
    if (P.str_expand) major = whnf(string_lit_to_ctor(major));
  } else {
    major = to_ctor_when_structure(induct, rec, major);
  }
  // get_rec_rule_for
  V mfn = head(major);
  if (tag(mfn) != V_CONST) return false;
  const u32* rule = nullptr;
  u32 mname = N[mfn].a;
  for (u32 i = 0; i < nrules; i++) {
    if (rules[1 + 3 * i] == mname) {
      rule = rules + 1 + 3 * i;
      break;
    }
  }
  if (!rule) return false;
  u32 nmajor = nargs(major);
  u32 nfields = rule[1];
  if (nfields > nmajor || LP[N[rec_fn].b] != rec->nlp) return false;
  // the rule's arguments: params, motives, minors, then the constructor's fields
  u32 nfixed = rec->n1 + rec->n3 + rec->n4;
  u32 base = stk.n;
  for (u32 i = 0; i < nfixed; i++) stk.push(arg(v, i));
  for (u32 i = 0; i < nfields; i++) stk.push(arg(major, nmajor - nfields + i));
  u32 nrhs = stk.n - base;
  u32 sub = mk_sub(rec->lps, rec->nlp, N[rec_fn].b);
  u32 used = 0;
  V rhs = apply_row(rule[2], subs[sub].root, stk, base, nrhs, &used);
  stk.n = base;
  if (used != nrhs) fast_fail("recursor rule is not a function of its arguments");
  if (na > major_idx + 1) rhs = mk_app(rhs, A.d + N[v].b + major_idx + 1, na - major_idx - 1);
  *out = rhs;
  return true;
}

bool FK::quot_reduce(V v, V* out) {
  V fn = N[v].a;
  u32 mk_pos, arg_pos;
  if (N[fn].a == WK.Quot_lift) {
    mk_pos = 5;
    arg_pos = 3;
  } else if (N[fn].a == WK.Quot_ind) {
    mk_pos = 4;
    arg_pos = 3;
  } else {
    return false;
  }
  u32 na = N[v].c;
  if (na <= mk_pos) return false;
  V mk = whnf(arg(v, mk_pos));
  V mk_fn = head(mk);
  if (tag(mk_fn) != V_CONST || N[mk_fn].a != WK.Quot_mk || nargs(mk) != 3) return false;
  V f = arg(v, arg_pos);
  V r = mk_app1(f, arg(mk, 2));
  u32 elim_arity = mk_pos + 1;
  if (na > elim_arity) r = mk_app(r, A.d + N[v].b + elim_arity, na - elim_arity);
  *out = r;
  return true;
}

// v is an application whose head is a constant.
bool FK::reduce_rec(V v, bool cheap_proj, V* out) {
  if (quot_init) {
    if (quot_reduce(v, out)) return true;
  }
  return ind_reduce(v, cheap_proj, out);
}

bool FK::reduce_proj_core(V c, u32 sname, u32 idx, V* out) {
  // String and ByteArray have eta, so recursors on their literals need only
  // these projections. The second field of a string, a proof, stays.
  if (tag(c) == V_STR) {
    if (format < 32) {
      // Lean 4.37: the literal as `String.ofList [..]`, then as any structure.
      if (!P.str_expand) return false;
      c = whnf(string_lit_to_ctor(c));
    } else {
      if (sname == WK.String && idx == 0 && P.str == STR_OK) {
        *out = mk_lit(V_BYTES, lit(c));
        return true;
      }
      return false;
    }
  }
  if (tag(c) == V_BYTES) {
    if (sname == WK.ByteArray && idx == 0 && P.bytes_data) {
      *out = byte_array_lit_data(c);
      return true;
    }
    return false;
  }
  V mk = head(c);
  if (tag(mk) != V_CONST) return false;
  const Decl* mk_info = decl_of(mk);
  if (!mk_info) fast_fail("unknown constant");
  if (mk_info->kind != DK_CTOR) return false;
  if (mk_info->n1 != sname) return false;
  u32 nparams = mk_info->n3;
  u32 na = nargs(c);
  if ((u64)nparams + idx < na) {
    *out = arg(c, nparams + idx);
    return true;
  }
  return false;
}

// ---------------------------------------------------------------------------
// Weak head normal form without unfolding.

// v is an application whose head is a function value.
V FK::beta(V v) {
  const VNode n = N[v];
  const VNode f = N[n.a];
  Env env = push(f.c, reads0(f.b) ? A[n.b] : PH);
  u32 used = 0;
  V r = apply_row(f.b, env, A, n.b + 1, n.c - 1, &used);
  used++;
  if (used < n.c) r = mk_app(r, A.d + N[v].b + used, n.c - used);
  return r;
}

V FK::whnf_core(V v, bool cheap_proj) {
  switch (tag(v)) {
    case V_APP: case V_PROJ: case V_LET: break;
    default: return v;
  }
  u32 m = cheap_proj ? M[v].corec : M[v].core;
  if (m) return m;
  return whnf_core_miss(v, cheap_proj);
}

V FK::whnf_core_miss(V v0, bool cheap_proj) {
  CHECK_STACK();
  V v = v0;
  for (;;) {
    tick();
    const VNode n = N[v];
    V next;
    switch (n.w & 15u) {
      case V_LET:
        next = n.c;   // zeta: the value is already in the body
        break;
      case V_PROJ: {
        if (n.b == 0xFFFFFFFFu) goto done;
        V c = cheap_proj ? whnf_core(n.c, true) : whnf(n.c);
        if (!reduce_proj_core(c, n.a, n.b, &next)) goto done;
        break;
      }
      case V_APP: {
        V h0 = n.a;
        u32 ht = tag(h0);
        if (ht == V_LAM) {
          next = beta(v);
          break;
        }
        if (ht == V_CONST) {
          // iota and quotient steps
          if (!reduce_rec(v, cheap_proj, &next)) goto done;
          break;
        }
        if (ht == V_PROJ || ht == V_LET) {
          V h = whnf_core(h0, cheap_proj);
          if (h == h0) goto done;
          next = mk_app(h, A.d + N[v].b, n.c);
          break;
        }
        goto done;
      }
      default: goto done;
    }
    v = next;
    switch (tag(v)) {
      case V_APP: case V_PROJ: case V_LET: {
        u32 m = cheap_proj ? M[v].corec : M[v].core;
        if (m) {
          v = m;
          goto done;
        }
        break;
      }
      default: goto done;
    }
  }
done:
  if (cheap_proj) {
    M[v0].corec = v;
  } else {
    M[v0].core = v;
    // What reduces fully reduces cheaply to the same: nothing was left to try.
  }
  return v;
}

// ---------------------------------------------------------------------------
// Unfolding definitions.

const Decl* FK::is_delta(V v) {
  V h = head(v);
  if (tag(h) != V_CONST) return nullptr;
  const Decl* d = decl_of(h);
  if (d && d->kind == DK_DEF && LP[N[h].b] == d->nlp) return d;
  return nullptr;
}

bool FK::unfold(V v, V* out) {
  u32 m = M[v].unf;
  if (m) {
    if (m == 1) return false;
    *out = m;
    return true;
  }
  const Decl* d = is_delta(v);
  if (!d) {
    M[v].unf = 1;
    return false;
  }
  const VNode n = N[v];
  V r;
  if ((n.w & 15u) == V_CONST) {
    u32 sub = mk_sub(d->lps, d->nlp, n.b);
    r = eval(d->value, subs[sub].root);
  } else {
    u32 sub = mk_sub(d->lps, d->nlp, N[n.a].b);
    u32 used = 0;
    r = apply_row(d->value, subs[sub].root, A, n.b, n.c, &used);
    if (used < n.c) r = mk_app(r, A.d + N[v].b + used, n.c - used);
  }
  M[v].unf = r;
  *out = r;
  return true;
}

// ---------------------------------------------------------------------------
// Natural number literals.

// Which native function of numbers a constant is: 0 if none.
static u32 nat_op_of(u32 fname) {
  const u32 fs[] = {WK.Nat_add, WK.Nat_sub, WK.Nat_mul, WK.Nat_pow, WK.Nat_gcd, WK.Nat_mod, WK.Nat_div,
                    WK.Nat_beq, WK.Nat_ble, WK.Nat_land, WK.Nat_lor, WK.Nat_xor, WK.Nat_shiftLeft,
                    WK.Nat_shiftRight};
  for (u32 i = 0; i < sizeof(fs) / sizeof(fs[0]); i++)
    if (fs[i] == fname) return i + 1;
  return 0;
}

bool FK::is_nat_op(V v) const {
  if (tag(v) != V_APP || N[v].c != 2) return false;
  V f = N[v].a;
  if (tag(f) != V_CONST || N[f].b != 0 || !P.nat_ok) return false;
  u32 op = nat_op_of(N[f].a);
  return op && P.op(op - 1);
}

bool FK::reduce_nat(V v, V* out) {
  if (!P.nat_ok) return false;
  if (tag(v) != V_APP) return false;
  const VNode n = N[v];
  V f = n.a;
  if (tag(f) != V_CONST || N[f].b != 0) return false;
  u32 fname = N[f].a;
  if (n.c == 1) {
    if (fname == WK.ByteArray_size) {
      if (!P.ba_size) return false;
      V a = whnf(A[n.b]);
      if (tag(a) != V_BYTES) return false;
      *out = mk_nat(lit(a)->len);
      return true;
    }
    if (fname == WK.Nat_succ) {
      V a = whnf(A[n.b]);
      if (!is_nat_lit_ext(a)) return false;
      if (tag(a) != V_NAT) {
        *out = mk_nat(1);
        return true;
      }
      if (nat_small(a) && nat_u64(a) != ~0ull) {
        *out = mk_nat(nat_u64(a) + 1);
        return true;
      }
      const BN* r = bn_succ(arena, nat_bn(a));
      if (nat_size_in_bytes(r) > NAT_MAX_SIZE) fast_fail("numeral too large");
      *out = mk_nat_bn(r);
      return true;
    }
    return false;
  }
  if (n.c != 2) return false;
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

  V arg1 = whnf(A[n.b]);
  if (op == GET) {
    if (tag(arg1) != V_BYTES) return false;
    V arg2 = whnf(A[N[v].b + 1]);
    if (!is_nat_lit_ext(arg2)) return false;
    const Str* ba = lit(arg1);
    u64 x = 0;
    if (tag(arg2) == V_NAT && nat_small(arg2) && nat_u64(arg2) < ba->len) x = ba->s[nat_u64(arg2)];
    *out = mk_nat(x);
    return true;
  }
  if (!is_nat_lit_ext(arg1)) return false;
  V arg2 = whnf(A[N[v].b + 1]);
  if (!is_nat_lit_ext(arg2)) return false;

  // Both below 2^64: most of what a proof ever computes.
  bool small1 = tag(arg1) != V_NAT || nat_small(arg1);
  bool small2 = tag(arg2) != V_NAT || nat_small(arg2);
  if (small1 && small2) {
    u64 a = tag(arg1) == V_NAT ? nat_u64(arg1) : 0;
    u64 b = tag(arg2) == V_NAT ? nat_u64(arg2) : 0;
    switch (op) {
      case ADD: {
        u64 r;
        if (!__builtin_add_overflow(a, b, &r)) { *out = mk_nat(r); return true; }
        break;
      }
      case SUB: *out = mk_nat(a > b ? a - b : 0); return true;
      case MUL: {
        u64 r;
        if (!__builtin_mul_overflow(a, b, &r)) { *out = mk_nat(r); return true; }
        break;
      }
      case MOD: *out = mk_nat(b == 0 ? a : a % b); return true;
      case DIV: *out = mk_nat(b == 0 ? 0 : a / b); return true;
      case BEQ: *out = a == b ? WKV(Bool_true) : WKV(Bool_false); return true;
      case BLE: *out = a <= b ? WKV(Bool_true) : WKV(Bool_false); return true;
      case LAND: *out = mk_nat(a & b); return true;
      case LOR: *out = mk_nat(a | b); return true;
      case XOR: *out = mk_nat(a ^ b); return true;
      case SHR: *out = mk_nat(b >= 64 ? 0 : a >> b); return true;
      case GCD: {
        while (b) {
          u64 t = a % b;
          a = b;
          b = t;
        }
        *out = mk_nat(a);
        return true;
      }
      default: break;
    }
  }

  Arena::Mark mark = arena.mark();
  u32 bigs_before = bigs.n;
  const BN* v1 = tag(arg1) == V_NAT ? nat_bn(arg1) : bn_from_u64(arena, 0);
  const BN* v2 = tag(arg2) == V_NAT ? nat_bn(arg2) : bn_from_u64(arena, 0);
  const BN* r = nullptr;
  switch (op) {
    case ADD: r = bn_add(arena, v1, v2); break;
    case SUB: r = bn_sub(arena, v1, v2); break;
    case MUL: r = bn_mul(arena, v1, v2); break;
    case POW: {
      if (!bn_fits_u64(v2) || bn_low(v2) > 0xFFFFFFFFull) fast_fail("exponent does not fit 32 bits");
      u64 k = bn_low(v2);
      bool base_gt_1 = !(bn_fits_u64(v1) && bn_low(v1) <= 1);
      if (base_gt_1 && k != 0 && nat_size_in_bytes(v1) > NAT_MAX_SIZE / k) fast_fail("numeral too large");
      r = bn_pow(arena, v1, k);
      break;
    }
    case GCD: r = bn_gcd(arena, v1, v2); break;
    case MOD: r = bn_mod(arena, v1, v2); break;
    case DIV: r = bn_div(arena, v1, v2); break;
    case BEQ: {
      bool eq = bn_eq(v1, v2);
      arena.release_to(mark);
      *out = eq ? WKV(Bool_true) : WKV(Bool_false);
      return true;
    }
    case BLE: {
      bool le = bn_cmp(v1, v2) <= 0;
      arena.release_to(mark);
      *out = le ? WKV(Bool_true) : WKV(Bool_false);
      return true;
    }
    case LAND: r = bn_and(arena, v1, v2); break;
    case LOR: r = bn_or(arena, v1, v2); break;
    case XOR: r = bn_xor(arena, v1, v2); break;
    case SHL: {
      if (bn_is_zero(v1)) {
        r = v1;
        break;
      }
      if (!bn_fits_u64(v2) || bn_low(v2) > 0xFFFFFFFFull) fast_fail("shift does not fit 32 bits");
      u64 k = bn_low(v2);
      if (nat_size_in_bytes(v1) + k / 8 + 1 > NAT_MAX_SIZE) fast_fail("numeral too large");
      r = bn_shl(arena, v1, k);
      break;
    }
    case SHR:
      if (!bn_fits_u64(v2)) r = bn_from_u64(arena, 0);
      else r = bn_shr(arena, v1, bn_low(v2));
      break;
    default: fast_fail("nat op");
  }
  if ((op == ADD || op == SUB || op == MUL) && nat_size_in_bytes(r) > NAT_MAX_SIZE) fast_fail("numeral too large");
  V res = mk_nat_bn(r);
  // The digits are kept only if this literal is new.
  if (bigs.n == bigs_before) arena.release_to(mark);
  *out = res;
  return true;
}

// ---------------------------------------------------------------------------
// Weak head normal form.

V FK::whnf(V v) {
  switch (tag(v)) {
    case V_APP: case V_PROJ: case V_LET: case V_CONST: break;
    default: return v;
  }
  u32 m = M[v].whnf;
  if (m) return m;
  return whnf_miss(v);
}

V FK::whnf_miss(V v) {
  CHECK_STACK();
  V t = v;
  V r;
  for (;;) {
    tick();
    V t1 = whnf_core(t);
    if (reduce_nat(t1, &r)) break;
    V next;
    if (!unfold(t1, &next)) {
      r = t1;
      break;
    }
    t = next;
    switch (tag(t)) {
      case V_APP: case V_PROJ: case V_LET: case V_CONST: {
        u32 m = M[t].whnf;
        if (m) {
          r = m;
          goto done;
        }
        break;
      }
      default:
        r = t;
        goto done;
    }
  }
done:
  M[v].whnf = r;
  return r;
}
