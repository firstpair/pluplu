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
  return mk_app1(WKV(Nat_succ), mk_nat_bn(bn_pred(arena, bigs[at(v).a])));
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
    r = mk_app2(cons, mk_app1(of_nat, mk_nat(c)), r);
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
    r = mk_app2(cons, mk_app1(of_nat, mk_nat(b->s[i])), r);
  }
  return mk_app2(mk_const(WK.Array_mk, l0), uint8, r);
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
  V app_type = whnf(type_of(e));
  V I = head(app_type);
  if (!is_const(I, induct->name)) return e;
  // mk_nullary_cnstr
  const u32* ctors = induct->ext + 1 + induct->ext[0];
  if (ctors[0] == 0) return e;
  u32 na = nargs(app_type);
  if (na < nparams) return e;
  V c = mk_const(ctors[1], at(I).b);
  V new_app = mk_app(c, rest(app_type) + (na - nparams), nparams);
  V new_type = type_of(new_app);
  if (!def_eq(app_type, new_type)) {
    // "Not equal" for want of budget must not end up in what is known of e.
    if (spent()) out_of_steps();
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
  V e_type = whnf(type_of(e));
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
  const u32 np = ctor->n3, na = nargs(e_type);
  if (na < np) fast_fail("structure type lacks parameters");
  if (ctor->n4 > MAX_FIELDS) fast_fail("too many fields");
  const u32 base = stk.n;
  for (u32 i = ctor->n4; i-- > 0;) stk.push(mk_proj(induct->name, i, e));
  for (u32 i = na - np; i < na; i++) stk.push(rest(e_type)[i]);
  V r = mk_app(mk_const(ctors[1], at(I).b), stk.d + base, stk.n - base);
  stk.n = base;
  return r;
}

// Only a closed lambda whose sole capture is f and whose body is
// literally f (f x) can double an offset. Check every layer, including
// the innermost function on a fresh local, before replacing the call.
bool FK::nat_translation(V fn, V a, V* out) {
  if (!P.op(::OP_ADD) || is_open(fn) || is_open(a)) return false;
  u32 depth = 0;
  while (tag(fn) == V_LAM) {
    const Row& app = G.nodes[body_row(fn)];
    if (node_tag(app.w) != T_APP) return false;
    const Row& f = G.nodes[app.a];
    const Row& inner = G.nodes[app.b];
    if (node_tag(f.w) != T_BVAR || f.a != 1 || node_tag(inner.w) != T_APP || inner.a != app.a ||
        node_tag(G.nodes[inner.b].w) != T_BVAR || G.nodes[inner.b].a != 0) break;
    if (++depth >= 64 || reads(at(fn).a) != 1 || dom(fn) != WKV(Nat)) return false;
    fn = whnf_core(rest(fn)[0]);
  }
  if (!depth || tag(fn) != V_LAM || dom(fn) != WKV(Nat)) return false;
  u32 saved = open_ty.n;
  V x = open_local(WKV(Nat));
  V term = inst(fn, x);
  bool ok = false;
  for (u32 i = 0; i < 8; i++) {
    V v = whnf_core(term);
    if (nargs(v) == 2 && is_const0(head(v), WK.Nat_add)) {
      if (arg(v, 0) != x || is_open(arg(v, 1))) break;
      V k = whnf(arg(v, 1));
      if (tag(k) != V_NAT || !nat_small(k) || nat_u64(k) > (~0ull >> depth)) break;
      *out = mk_app2(head(v), a, mk_nat(nat_u64(k) << depth));
      ok = true;
      break;
    }
    if (!unfold(v, &term)) break;
  }
  close_locals(saved);
  return ok;
}

bool FK::ind_reduce(V v, bool cheap_proj, V* out) {
  V rec_fn = at(v).a;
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
  u32 na = nargs(v);
  u64 major_idx64 = (u64)rec->n1 + rec->n3 + rec->n4 + rec->n2;
  if (major_idx64 >= na) return false;
  u32 major_idx = (u32)major_idx64;
  V major = arg(v, major_idx);
  if (rec->flags & RF_K) major = to_ctor_when_K(induct, rec->n1, major);
  if (!is_proof(major)) major = whnf(major);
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
  u32 mname = at(mfn).a;
  for (u32 i = 0; i < nrules; i++) {
    if (rules[1 + 3 * i] == mname) {
      rule = rules + 1 + 3 * i;
      break;
    }
  }
  if (!rule) return false;
  u32 nmajor = nargs(major);
  u32 nfields = rule[1];
  if (nfields > nmajor || LP[at(rec_fn).b] != rec->nlp) return false;
  // The rule's arguments: params, motives, minors, then the constructor's
  // fields. A frame has the last first.
  const u32 nfixed = rec->n1 + rec->n3 + rec->n4, nrhs = nfixed + nfields;
  need_cells(nrhs);
  V* const save = fsp;
  V* t = fsp - nrhs;
  const V* fields = rest(major);
  const V* fixed = rest(v) + (na - nfixed);
  for (u32 i = 0; i < nfields; i++) t[i] = fields[i];
  for (u32 i = 0; i < nfixed; i++) t[nfields + i] = fixed[i];
  fsp = t;
  u32 used = 0;
  V rhs = eval_call(rule[2], sub_of(rec_fn), t, nrhs, &used);
  fsp = save;
  if (used != nrhs) fast_fail("recursor rule is not a function of its arguments");
  if (na == major_idx + 2 && tag(rhs) == V_LAM && !cheap_proj && nat_translation(rhs, arg(v, major_idx + 1), out))
    return true;
  *out = mk_app(rhs, rest(v), na - major_idx - 1);
  return true;
}

bool FK::quot_reduce(V v, V* out) {
  V fn = at(v).a;
  u32 mk_pos, arg_pos;
  if (at(fn).a == WK.Quot_lift) {
    mk_pos = 5;
    arg_pos = 3;
  } else if (at(fn).a == WK.Quot_ind) {
    mk_pos = 4;
    arg_pos = 3;
  } else {
    return false;
  }
  u32 na = nargs(v);
  if (na <= mk_pos) return false;
  V mk = whnf(arg(v, mk_pos));
  V mk_fn = head(mk);
  if (!is_const(mk_fn, WK.Quot_mk) || nargs(mk) != 3) return false;
  V r = mk_app1(arg(v, arg_pos), arg(mk, 2));
  *out = mk_app(r, rest(v), na - (mk_pos + 1));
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

// A fold can wrap its predicate in a new function at every step:
//   fun i h => g i (proof i h)
// When g ignores its second argument the two calls compute the same
// value. The functions themselves may even have different domains.
// Follow only captured functions, recording the result for every link.
static NOINLINE V dropping_second(FK& k, V f) {
  const u32 base = k.stk.n;
  V target = PH;
  while (!k.at(f).pass) {
    const Row& inner = G.nodes[k.body_row(f)];
    if (node_tag(inner.w) != T_LAM) break;
    if (!FK::reads0(inner.b)) { target = f; break; }
    const Row& body = G.nodes[inner.b];
    if (node_tag(body.w) != T_APP) break;
    const Row& call = G.nodes[body.a];
    if (node_tag(call.w) != T_APP) break;
    const Row& arg = G.nodes[call.b];
    const Row& fn = G.nodes[call.a];
    if (node_tag(arg.w) != T_BVAR || arg.a != 1 || node_tag(fn.w) != T_BVAR || fn.a < 2 || fn.a >= 65) break;
    const u64 bit = 1ull << (fn.a - 2);
    const u64 mask = k.reads(k.at(f).a);
    if (!(mask & bit)) break;
    V g = k.rest(f)[vec::count(mask & (bit - 1))];
    if (k.tag(g) != V_LAM) break;
    k.tick();
    k.stk.push(f);
    f = g;
  }
  if (k.at(f).pass) target = k.at(f).pass;
  else k.at(f).pass = target;
  while (k.stk.n > base) {
    V link = k.stk.pop();
    k.at(link).pass = k.keep(link, target);
  }
  return target;
}

// The body with the arguments in place, for as many as f takes.
V FK::apply(V f, const V* as, u32 n) {
  tick();
  left_out++;
  if (n >= 2) {
    V g = at(f).pass;
    if (!g) g = dropping_second(*this, f);
    if (g != PH) f = g;
  }
  u32 row = at(f).a, k = 0;
  do {
    row = G.nodes[row].b;
    k++;
  } while (k < n && node_tag(G.nodes[row].w) == T_LAM);
  V* const save = fsp;
  u64 cx;
  const V* top;
  if (closed_row(at(f).a)) {
    top = as + (n - k);
    cx = (u64)k << 32 | at(f).w >> VSUB_SHIFT;
  } else {
    V* t = open_frame(f, k, &cx) - k;
    for (u32 i = 0; i < k; i++) t[i] = as[n - k + i];
    cx += k * CELL;
    top = t;
  }
  // Keep extending the frame while the next beta step is visible in
  // the body. Closing over the entire prefix at each step is quadratic.
  while (node_tag(G.nodes[row].w) == T_APP) {
    const Row& app = G.nodes[row];
    const Row& fn = G.nodes[app.a];
    if (node_tag(fn.w) != T_LAM) break;
    tick();
    const V arg = reads0(fn.b) ? value(app.b, top, cx) : PH;
    V* t = grow_frame(top, cx, 1) - 1;
    *t = arg;
    top = t;
    cx += CELL;
    row = fn.b;
  }
  V r = eval(row, top, cx);
  fsp = save;
  return mk_app(r, as, n - k);
}

NOINLINE V FK::whnf_core_miss(V v0, bool cheap_proj) {
  FK_CHECK_STACK();
  V v = v0;
  for (;;) {
    tick();
    const V h0 = at(v).a;
    V next;
    if (tag(v) == V_PROJ) {
      const V s = at(v).b;
      if (cheap_proj) {
        if (!reduce_proj_core(whnf_core(s, true), h0, field(v), &next)) break;
      } else {
        next = read_field(s, h0, field(v));
        if (!next) break;
      }
    } else {
      const u32 ht = tag(h0);
      if (ht == V_CONST) {
        // iota and quotient steps
        if (!reduce_rec(v, cheap_proj, &next)) break;
      } else if (ht == V_PROJ) {
        V h = whnf_core(h0, cheap_proj);
        if (h == h0) break;
        next = mk_app(h, rest(v), nargs(v));
      } else {
        break;
      }
    }
    v = next;
    if (!may_core(v)) break;
    if (u32 m = cheap_proj ? at(v).corec : at(v).core) {
      v = m;
      break;
    }
  }
  keep(v0, v);
  if (cheap_proj) at(v0).corec = v;
  else at(v0).core = v;
  return v;
}

// ---------------------------------------------------------------------------
// Unfolding definitions.

void FK::find_field_fn(FieldFn& f, const Decl* d) {
  f = FieldFn{d, 0, 0, 0};
  if (d->kind != DK_DEF || !closed_row(d->value)) return;
  u32 row = d->value, n = 0;
  while (node_tag(G.nodes[row].w) == T_LAM) {
    row = G.nodes[row].b;
    n++;
  }
  const Row& p = G.nodes[row];
  if (!n || node_tag(p.w) != T_PROJ) return;
  const Row& s = G.nodes[p.c];
  if (node_tag(s.w) == T_BVAR && s.a == 0) f = FieldFn{d, n, p.a, p.b};
}

bool FK::unfold(V v, V* out) {
  if (!may_unfold(v)) return false;
  if (u32 m = at(v).unf) {
    *out = m;
    return true;
  }
  // Nat.add recurses on its right operand. Its admitted zero equation
  // works with an open left operand too. After the first step only look
  // for zeros already known or exposed by one ordinary unfolding.
  if (is_open(v) && is_nat_op(v) && is_const0(head(v), WK.Nat_add)) {
    V x = v;
    do {
      V y = arg(x, 1);
      if (!is_nat_zero(y)) {
        if (!is_open(y) || is_nat_op(y) || !unfold(y, &y)) break;
        if (!is_nat_zero(y)) {
          if (tag(y) != V_APP && tag(y) != V_PROJ && tag(y) != V_CONST) break;
          V z = x == v ? whnf(y) : at(y).whnf;
          if (!z || !is_nat_zero(z)) break;
        }
      }
      tick();
      x = arg(x, 0);
    } while (is_open(x) && nargs(x) == 2 && head(x) == head(v));
    if (x != v) {
      *out = at(v).unf = x;
      return true;
    }
  }
  const Decl* d = is_delta(v);
  V r;
  if (tag(v) == V_CONST) {
    r = eval_decl(d->value, sub_of(v));
  } else if (is_field_call(v)) {
    // Instances are found inside one another, by a chain of such calls. The
    // projection in between would be made only to be reduced.
    FK_CHECK_STACK();
    const FieldFn f = field_fn(d);
    const V s = arg(v, f.arity - 1);
    r = read_field(s, f.sname, f.idx);
    if (!r) {
      r = mk_proj(f.sname, f.idx, s);
      if (tag(r) == V_PROJ) at(r).core = at(r).corec = r;
    }
    r = mk_app(r, rest(v), nargs(v) - f.arity);
  } else {
    const u32 n = nargs(v);
    u32 used = 0;
    fetch_decl(d->value);
    r = eval_call(d->value, sub_of(at(v).a), rest(v), n, &used);
    r = mk_app(r, rest(v), n - used);
  }
  at(v).unf = keep(v, r);
  *out = r;
  return true;
}

// ---------------------------------------------------------------------------
// Natural number literals.

bool FK::reduce_nat_op(V v, V* out) {
  if (tag(v) != V_APP) return false;
  const u32 op = at(at(v).a).w >> VSUB_SHIFT;
  if (op == OP_SIZE) {
    if (nargs(v) != 1) return false;
    V a = whnf(arg(v, 0));
    if (tag(a) != V_BYTES) return false;
    *out = mk_nat(lit(a)->len);
    return true;
  }
  if (op == OP_SUCC) {
    if (nargs(v) != 1) return false;
    V a = whnf(arg(v, 0));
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
  if (nargs(v) != 2) return false;

  V arg1 = whnf(arg(v, 0));
  if (op == OP_GET) {
    if (tag(arg1) != V_BYTES) return false;
    V arg2 = whnf(arg(v, 1));
    if (!is_nat_lit_ext(arg2)) return false;
    const Str* ba = lit(arg1);
    // The index can be the constant Nat.zero as well as a numeral.
    const u64 i = tag(arg2) != V_NAT ? 0 : nat_small(arg2) ? nat_u64(arg2) : ~0ull;
    *out = mk_nat(i < ba->len ? ba->s[i] : 0);
    return true;
  }
  if (!is_nat_lit_ext(arg1)) return false;
  V arg2 = whnf(arg(v, 1));
  if (!is_nat_lit_ext(arg2)) return false;

  // Both below 2^64: most of what a proof ever computes.
  bool small1 = tag(arg1) != V_NAT || nat_small(arg1);
  bool small2 = tag(arg2) != V_NAT || nat_small(arg2);
  if (small1 && small2) {
    u64 a = tag(arg1) == V_NAT ? nat_u64(arg1) : 0;
    u64 b = tag(arg2) == V_NAT ? nat_u64(arg2) : 0;
    switch (op) {
      case OP_ADD: {
        u64 r;
        if (!__builtin_add_overflow(a, b, &r)) { *out = mk_nat(r); return true; }
        break;
      }
      case OP_SUB: *out = mk_nat(a > b ? a - b : 0); return true;
      case OP_MUL: {
        u64 r;
        if (!__builtin_mul_overflow(a, b, &r)) { *out = mk_nat(r); return true; }
        break;
      }
      case OP_MOD: *out = mk_nat(b == 0 ? a : a % b); return true;
      case OP_DIV: *out = mk_nat(b == 0 ? 0 : a / b); return true;
      case OP_BEQ: *out = a == b ? WKV(Bool_true) : WKV(Bool_false); return true;
      case OP_BLE: *out = a <= b ? WKV(Bool_true) : WKV(Bool_false); return true;
      case OP_LAND: *out = mk_nat(a & b); return true;
      case OP_LOR: *out = mk_nat(a | b); return true;
      case OP_XOR: *out = mk_nat(a ^ b); return true;
      case OP_SHR: *out = mk_nat(b >= 64 ? 0 : a >> b); return true;
      case OP_GCD: {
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
    case OP_ADD: r = bn_add(arena, v1, v2); break;
    case OP_SUB: r = bn_sub(arena, v1, v2); break;
    case OP_MUL: r = bn_mul(arena, v1, v2); break;
    case OP_POW: {
      if (!bn_fits_u64(v2) || bn_low(v2) > 0xFFFFFFFFull) fast_fail("exponent does not fit 32 bits");
      u64 k = bn_low(v2);
      bool base_gt_1 = !(bn_fits_u64(v1) && bn_low(v1) <= 1);
      if (base_gt_1 && k != 0 && nat_size_in_bytes(v1) > NAT_MAX_SIZE / k) fast_fail("numeral too large");
      r = bn_pow(arena, v1, k);
      break;
    }
    case OP_GCD: r = bn_gcd(arena, v1, v2); break;
    case OP_MOD: r = bn_mod(arena, v1, v2); break;
    case OP_DIV: r = bn_div(arena, v1, v2); break;
    case OP_BEQ: {
      bool eq = bn_eq(v1, v2);
      arena.release_to(mark);
      *out = eq ? WKV(Bool_true) : WKV(Bool_false);
      return true;
    }
    case OP_BLE: {
      bool le = bn_cmp(v1, v2) <= 0;
      arena.release_to(mark);
      *out = le ? WKV(Bool_true) : WKV(Bool_false);
      return true;
    }
    case OP_LAND: r = bn_and(arena, v1, v2); break;
    case OP_LOR: r = bn_or(arena, v1, v2); break;
    case OP_XOR: r = bn_xor(arena, v1, v2); break;
    case OP_SHL: {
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
    case OP_SHR:
      if (!bn_fits_u64(v2)) r = bn_from_u64(arena, 0);
      else r = bn_shr(arena, v1, bn_low(v2));
      break;
    default: fast_fail("nat op");
  }
  if ((op == OP_ADD || op == OP_SUB || op == OP_MUL) && nat_size_in_bytes(r) > NAT_MAX_SIZE) fast_fail("numeral too large");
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
    case V_APP: case V_PROJ: case V_CONST: break;
    default: return v;
  }
  u32 m = at(v).whnf;
  if (m) return m;
  return whnf_miss(v);
}

void FK::find_field_row(FieldRow& f, const Decl* d, u32 sname, u32 idx) {
  field_rows_used = true;
  f = FieldRow{d, sname, idx, NONE, 0, 0};
  if (!closed_row(d->value)) return;
  u32 row = d->value, n = 0, lets = 0, m = 0;
  for (; node_tag(G.nodes[row].w) == T_LAM; n++) row = G.nodes[row].b;
  for (; node_tag(G.nodes[row].w) == T_LET; lets++) row = G.nodes[row].c;
  if (n > 0xFFFF || lets >= 60) return;
  u32 h = row;
  for (; node_tag(G.nodes[h].w) == T_APP; m++) h = G.nodes[h].a;
  if (node_tag(G.nodes[h].w) != T_CONST) return;
  const Decl* c = find(G.nodes[h].a);
  if (!c || c->kind != DK_CTOR || c->n1 != sname || (u64)c->n3 + idx >= m) return;
  for (u32 i = m - 1 - (c->n3 + idx); i > 0; i--) row = G.nodes[row].a;
  f.row = G.nodes[row].b;
  f.arity = (u16)n;
  f.lets = (u16)lets;
}

// A field of the structure that s reduces to; 0 if it does not get that far.
// Most structures are instances, and their definitions say outright how they
// are made of their fields, twenty of them at times. Then this one is read where
// the file has it and the others are not made. So the normal form of s may
// remain unknown.
V FK::read_field(V s, u32 sname, u32 idx) {
  V r;
  for (;;) {
    tick();
    s = whnf_core(s);
    if (!may_unfold(s) || at(s).whnf) return reduce_proj_core(whnf(s), sname, idx, &r) ? r : 0;
    if (V u = at(s).unf) {
      s = u;
      continue;
    }
    const Decl* d = is_delta(s);
    const u32 n = nargs(s);
    const FieldRow f = field_row(d, sname, idx);
    if (f.row == NONE || f.arity != n) {
      unfold(s, &s);
      continue;
    }
    u64 cx = (u64)n << 32 | sub_of(head(s));
    const V* as = n ? rest(s) : nullptr;
    if (LIKELY(!f.lets)) return keep(s, value(f.row, as, cx));
    // Of the lets only those that the field mentions, or another of these.
    // Bit i: the i-th let from inside.
    u32 row = d->value, lr[60];
    for (u32 i = 0; i < n; i++) row = G.nodes[row].b;
    for (u32 i = f.lets; i-- > 0; row = G.nodes[row].c) lr[i] = G.nodes[row].b;
    const u64 all = (1ull << f.lets) - 1;
    u64 need = reads(f.row) & all;
    for (u32 i = 0; i < f.lets; i++)
      if ((need >> i) & 1u) need |= (reads(lr[i]) << (i + 1)) & all;
    V* const save = fsp;
    V* t = grow_frame(as, cx, f.lets);
    for (u32 i = f.lets; i-- > 0;) {
      const V x = (need >> i) & 1u ? value(lr[i], t, cx) : PH;
      *--t = x;
      cx += CELL;
    }
    r = value(f.row, t, cx);
    fsp = save;
    return keep(s, r);
  }
}

// Only the list operations admitted in prelude.cpp. Work on values in
// whnf. Reducing during row evaluation could hide unchecked arguments.
// An in-bounds set changes one head, leaving the rest of the spine
// intact. The cons equations suffice. Nothing is assumed about set on nil.
bool FK::reduce_length(V v, V* out) {
  const V raw = arg(v, 1);
  if (sized_list && list_size && P.list_set != NONE) {
    V p = whnf_core(raw);
    if (nargs(p) == 2 && unfold(p, &p)) p = whnf_core(p);  // e.g. Array.toList
    if (nargs(p) == 4 && is_const(head(p), P.list_set) && lvls(head(p))[0] == 1 &&
        arg(p, 1) == sized_list && find(P.list_set)) {
      const u64 n = list_size;  // the index may compute another length
      V i = whnf(arg(p, 2));
      if (tag(i) == V_NAT && nat_small(i) && nat_u64(i) < n) {
        sized_list = raw;
        list_size = n;
        *out = mk_nat(n);
        return true;
      }
    }
  }
  V xs = raw;
  for (u64 n = 0;; n++) {
    tick();
    V list = whnf(xs);
    if (nargs(list) == 1 && is_const(head(list), WK.List_nil) && lvls(head(list))[0] == 1) {
      sized_list = raw;
      list_size = n;
      *out = mk_nat(n);
      return true;
    }
    if (nargs(list) != 3 || !is_const(head(list), WK.List_cons) || lvls(head(list))[0] != 1) {
      if (!n) return false;
      V r = mk_app2(head(v), arg(v, 0), xs);
      while (n--) r = mk_app1(WKV(Nat_succ), r);
      *out = r;
      return true;
    }
    xs = arg(list, 2);
  }
}

bool FK::reduce_list(V v, V* out) {
  if (tag(v) != V_APP) return false;
  V f = head(v);
  if (tag(f) != V_CONST) return false;
  u32 name = at(f).a;

  // elem a [] = false, elem a (h :: t) = (a == h) || elem a t.
  // Compute the file's comparison in its original argument order.
  // A neutral comparison or tail leaves exactly the remaining call.
  if (name == P.list_elem) {
    if (nargs(v) != 4 || lvls(f)[0] != 1 || !find(name) || !find(P.beq)) return false;
    V alpha = arg(v, 0), inst = arg(v, 1), a = arg(v, 2);
    V xs = arg(v, 3);
    V cmp = mk_const(P.beq, at(f).b);
    for (;;) {
      tick();
      V list = whnf(xs);
      if (nargs(list) == 1 && is_const(head(list), WK.List_nil) && lvls(head(list))[0] == 1) {
        *out = WKV(Bool_false);
        return true;
      }
      if (nargs(list) != 3 || !is_const(head(list), WK.List_cons) || lvls(head(list))[0] != 1) break;
      V args[4 + SPARE] = {arg(list, 1), a, inst, alpha};
      V b = whnf(mk_app(cmp, args, 4));
      if (is_const0(b, WK.Bool_true)) { *out = b; return true; }
      if (!is_const0(b, WK.Bool_false)) break;
      xs = arg(list, 2);
    }
    if (xs == arg(v, 3)) return false;
    V args[4 + SPARE] = {xs, a, inst, alpha};
    *out = mk_app(f, args, 4);
    return true;
  }
  if (!P.list_op(name) || nargs(v) != P.list_arity(name) || lvls(f)[0] != 1) return false;
  if (name == P.list_length) return reduce_length(v, out);
  V alpha = arg(v, 0);
  auto cons = [&](V h, V t) {
    V args[] = {t, h, alpha};
    return mk_app(mk_const(WK.List_cons, at(f).b), args, 3);
  };
  if (name == P.list_concat) {
    // Each push onto an array hides another concat behind a projection.
    // Keep the elements last first, with one unfolding to see each link.
    auto link = [&](V p) { return nargs(p) == 3 && head(p) == f && arg(p, 0) == alpha; };
    const u32 base = stk.n;
    V xs;
    for (;;) {
      tick();
      stk.push(arg(v, 2));
      xs = arg(v, 1);
      V p = whnf_core(xs);
      if (!link(p)) {
        if (nargs(p) != 2 || !unfold(p, &p)) break;
        p = whnf_core(p);
        if (!link(p)) break;
      }
      v = p;
    }
    xs = whnf(xs);
    if (nargs(xs) == 1 && is_const(head(xs), WK.List_nil) && lvls(head(xs))[0] == 1) {
      // All the way from nil: build each cons just once.
      for (u32 i = base; i < stk.n; i++) xs = cons(stk[i], xs);
      stk.n = base;
      *out = xs;
      return true;
    }
    if (nargs(xs) == 3 && is_const(head(xs), WK.List_cons) && lvls(head(xs))[0] == 1) {
      // Push each concat past the same head, leaving the tail alone.
      V tail = arg(xs, 2);
      while (stk.n > base) {
        V args[] = {stk.pop(), tail, alpha};
        tail = mk_app(f, args, 3);
      }
      *out = cons(arg(xs, 1), tail);
      return true;
    }
    stk.n = base;
    return false;
  }
  V xs = whnf(arg(v, 1));
  if (nargs(xs) != 3 || !is_const(head(xs), WK.List_cons) || lvls(head(xs))[0] != 1) return false;
  V tail = arg(xs, 2);
  V i = arg(v, 2);
  if (name == P.list_get_fin) {
    V fin = whnf(i);
    if (nargs(fin) != 3 || !is_const0(head(fin), P.fin_mk)) return false;
    i = arg(fin, 1);
  }
  i = whnf(i);
  if (tag(i) != V_NAT || !nat_small(i)) return false;
  u64 n = nat_u64(i);
  if (name == P.list_get_fin || name == P.list_get_d) {
    while (n) {
      tick();
      xs = whnf(arg(xs, 2));
      if (nargs(xs) != 3 || !is_const(head(xs), WK.List_cons) || lvls(head(xs))[0] != 1) return false;
      n--;
    }
    *out = arg(xs, 1);
  } else if (!n) *out = cons(arg(v, 3), tail);
  else {
    V args[] = {arg(v, 3), mk_nat(n - 1), tail, alpha};
    *out = cons(arg(xs, 1), mk_app(f, args, 4));
  }
  return true;
}

NOINLINE V FK::whnf_miss(V v) {
  FK_CHECK_STACK();
  V t = v;
  V r;
  for (;;) {
    tick();
    V t1 = whnf_core(t);
    if (reduce_nat(t1, &r)) break;
    V next;
    if (!reduce_list(t1, &next) && !unfold(t1, &next)) {
      r = t1;
      break;
    }
    t = next;
    switch (tag(t)) {
      case V_APP: case V_PROJ: case V_CONST: {
        u32 m = at(t).whnf;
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
  at(v).whnf = keep(v, r);
  return r;
}
