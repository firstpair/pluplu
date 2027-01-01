// The fast kernel's typing and conversion. The rules are Lean's
// (kernel/type_checker.cpp), as the reference kernel has them; what differs is
// how terms are held.
//
//  - Rows are checked where they stand, with a frame that gives each loose
//    variable its value: a local for an opened binder, its value for a let.
//    What comes out is the row's type, a value.
//  - The type of a function `fun x : A => b` is not built. It is the value
//    V_PILAM: asked for its codomain at x, it types b at x. So no term is ever
//    abstracted over a variable.
//  - A function that is to have a given type is taken through its binders side
//    by side with that type, and neither is made a value on the way.
//  - A value is its row with the values of the variables put in, so where the
//    value has been checked the row need not be. The exception are rows with a
//    let, whose type and value the value of the row no longer shows.
#include "fast.h"
#include "ref.h"

// A reduction may go on this far beyond the budget of the guess it is part of
// (its result is kept, so the work is not lost), and one side of a comparison
// this far before the other gets its turn.
static const u64 WHNF_SLACK = 4096, WHNF_WAIT = 8192;

static FORCE_INLINE u64 pair_key(u32 a, u32 b) {
  return a < b ? ((u64)a << 32) | b : ((u64)b << 32) | a;
}

// ---------------------------------------------------------------------------
// Types of values that are known to be well typed.

V FK::ensure_sort(V t) {
  if (tag(t) == V_SORT) return t;
  V n = whnf(t);
  if (tag(n) == V_SORT) return n;
  fast_fail("type expected");
}

V FK::ensure_pi(V t) {
  if (is_pi(t)) return t;
  V n = whnf(t);
  if (is_pi(n)) return n;
  fast_fail("function expected");
}

bool FK::is_prop(V type) {
  const u32 marks = at(type).ty;
  if (marks & (TY_PROP | TY_TYPE)) return marks & TY_PROP;
  const V h = head(type);
  bool r;
  switch (tag(h)) {
    case V_SORT: return false;
    case V_CONST: {
      const u64 ci = info(h);
      if (ci & (CI_PROP | CI_TYPE)) return ci & CI_PROP;
      break;
    }
    case V_PI: {
      if (h != type) break;   // applied to something, in a declaration that is wrong
      const int k = row_is_prop(at(type).a);
      if (k == 2) break;
      r = k == 1;
      at(type).ty |= r ? TY_PROP : TY_TYPE;
      return r;
    }
    default: break;
  }
  V s = ensure_sort(type_of(type));
  r = L.normalizes_to_zero(at(s).a);
  at(type).ty |= r ? TY_PROP : TY_TYPE;
  return r;
}

int FK::known_proof(V v) const {
  const u32 marks = at(v).ty;
  if (marks & TY_DATA) return Q_FALSE;
  if (marks & TY_PROOF) return Q_TRUE;
  switch (tag(v)) {
    case V_APP: case V_CONST: {
      const V h = head(v);
      if (tag(h) != V_CONST) return Q_UNDEF;
      const u64 ci = info(h);
      return ci & CI_DATA ? Q_FALSE : ci & CI_PROOF ? Q_TRUE : Q_UNDEF;
    }
    case V_LAM: case V_LOCAL: case V_PROJ: return Q_UNDEF;
    default: return Q_FALSE;   // types and literals
  }
}

bool FK::is_proof(V v) {
  const int k = known_proof(v);
  if (k != Q_UNDEF) return k == Q_TRUE;
  const bool r = is_prop(type_of(v));
  at(v).ty |= r ? TY_PROOF : TY_DATA;
  return r;
}

V FK::open_local(V d) {
  bool found;
  u32* c = lcount.slot(d, &found);
  if (!found) *c = 0;
  u32 k = (*c)++;
  open_ty.push(d);
  return mk_local(k, d);
}

void FK::close_locals(u32 left) {
  while (open_ty.n > left) (*lcount.find(open_ty.pop()))--;
}

V FK::const_type(V c) {
  const Decl* d = decl_of(c);
  if (!d) fast_fail("unknown constant");
  return AS(FOR_DECL, eval_decl(d->type, sub_of(c)));
}

// A literal has a type only in a prelude that gives it one (prelude.h).
V FK::infer_lit(V v) {
  u32 t = tag(v);
  if (t == V_NAT) {
    if (!P.nat_ok) fast_fail("number literal, but Nat is not Lean's Nat");
    get(WK.Nat);
    if (!nat_small(v) && nat_size_in_bytes(bigs[at(v).a]) > NAT_MAX_SIZE) fast_fail("numeral too large");
    return WKV(Nat);
  }
  if (t == V_STR) {
    if (P.str != STR_OK) fast_fail("string literal without Lean's String");
    get(WK.String);
    if (P.str_by_oflist) {
      get(WK.String_ofList);
      get(WK.Char_ofNat);
      get(WK.List_cons);
      get(WK.List_nil);
      get(WK.Nat);
    }
    return WKV(String);
  }
  if (P.bytes != STR_OK) fast_fail("byte array literal without Lean's ByteArray");
  get(WK.ByteArray);
  return WKV(ByteArray);
}

// The type left after the arguments. Through the binders as the file wrote
// them: only what is left at the end is made a value.
V FK::type_of_app(V v) {
  const V h = at(v).a;
  u32 i = nargs(v);           // arguments still to come
  const V* as = rest(v);      // last first: the next is as[i - 1]
  V* const save = fsp;
  V T = type_of(h);
  while (i) {
    T = ensure_pi(T);
    if (V c = at(T).cod) {
      T = c;
      i--;
      continue;
    }
    const bool lam = tag(T) == V_PILAM;
    const u32 want = lam ? (u32)T_LAM : (u32)T_PI;
    const u32 row0 = at(T).a;
    u32 row = row0, k = 0;
    do {
      row = G.nodes[row].b;
      k++;
    } while (k < i && row_tag(row) == want);
    i -= k;
    const V* top;
    u64 cx;
    if (closed_row(row0)) {
      top = args_frame(as + i, k);
      cx = k * CELL | at(T).w >> VSUB_SHIFT;
    } else {
      top = vec::put_front(open_frame(T, k, &cx), as + i, k);
      cx += k * CELL;
    }
    T = AS(FOR_INFER, lam ? typed<false>(row, top, cx) : value(row, top, cx));
    fsp = save;
  }
  return T;
}

// The type of field idx of a structure, given the structure's type.
template <class F> V FK::proj_type(V stype, u32 sname, u32 idx, F&& structure) {
  V type = whnf(stype);
  if (idx > VSUB_MAX) fast_fail("invalid projection");
  V I = head(type);
  const u32 na = nargs(type);
  if (!is_const(I, sname)) fast_fail("invalid projection");
  const Decl* I_info = get(sname);
  if (I_info->kind != DK_INDUCT) fast_fail("invalid projection");
  const u32* ctors = I_info->ext + 1 + I_info->ext[0];
  if (format >= 32) {
    if (!(I_info->flags & IF_PROJECTIONS)) fast_fail("invalid projection");
    if (na != I_info->n1) fast_fail("invalid projection");
  } else {
    // Lean 4.37: any one-constructor type; out of a proposition only proofs.
    if (ctors[0] != 1 || (u64)na != (u64)I_info->n1 + I_info->n2) fast_fail("invalid projection");
  }
  if (ctors[0] != 1) fast_fail("invalid projection");
  const bool prop_type = format < 32 && is_prop(type);
  const Decl* c_info = get(ctors[1]);
  if (c_info->nlp != LP[at(I).b]) fast_fail("universe level count mismatch");
  need_closed(c_info->type);
  const u32 np = I_info->n1, total = np + idx;
  u32 row = c_info->type, k = 0;
  while (k < total && row_tag(row) == T_PI) {
    row = G.nodes[row].b;
    k++;
  }
  if (prop_type || k < total || row_tag(row) != T_PI) return proj_type_slow(type, sname, idx, structure(), prop_type);
  // As written: the parameters, then the fields before this one, of which
  // only those that its type mentions are made.
  const u32 d = G.nodes[row].a;
  V* const save = fsp;
  V* const t = vec::leave_front(grow_frame(rest(type) + (na - np), np * CELL, idx), idx);
  u32 need = 0;
  if (idx) {
    u64 m = reads(d);
    need = m >> 63 || (m & (idx < 63 ? (1ull << idx) - 1 : ~0ull)) ? 1 : 0;
  }
  if (need) {
    const V s = structure();
    for (u32 j = 0; j < idx; j++) vec::put_at(t, j, mk_proj(sname, idx - 1 - j, s));
  } else {
    for (u32 j = 0; IN_DEBUG && j < idx; j++) t[j] = PH;
  }
  V r = AS(FOR_INFER, value(d, t, (u64)total << 32 | mk_sub(c_info->lps, c_info->nlp, at(I).b)));
  fsp = save;
  return r;
}

// The same step by step, with whatever reduction the constructor's type needs.
NOINLINE V FK::proj_type_slow(V type, u32 sname, u32 idx, V s, bool prop_type) {
  V I = head(type);
  const Decl* I_info = get(sname);
  const Decl* c_info = get(I_info->ext[1 + I_info->ext[0] + 1]);
  V r = AS(FOR_INFER, eval_decl(c_info->type, mk_sub(c_info->lps, c_info->nlp, at(I).b)));
  for (u32 i = 0; i < I_info->n1; i++) {
    r = whnf(r);
    if (tag(r) != V_PI) fast_fail("invalid projection");
    r = inst(r, arg(type, i));
  }
  for (u32 i = 0; i < idx; i++) {
    r = whnf(r);
    if (tag(r) != V_PI) fast_fail("invalid projection");
    if (body_reads0(r)) {
      if (prop_type && !is_prop(dom(r))) fast_fail("invalid projection");
      r = inst(r, mk_proj(sname, i, s));
    } else {
      r = inst(r, PH);
    }
  }
  r = whnf(r);
  if (tag(r) != V_PI) fast_fail("invalid projection");
  r = dom(r);
  if (prop_type && !is_prop(r)) fast_fail("invalid projection");
  return r;
}

V FK::type_of_miss(V v) {
  FK_CHECK_STACK();
  tick();
  const u32 w = at(v).w;
  V r;
  switch (w & 15u) {
    case V_SORT: r = mk_sort(L.succ(at(v).a)); break;
    case V_CONST: r = const_type(v); break;
    case V_LOCAL: r = at(v).b; break;
    case V_NAT: case V_STR: case V_BYTES: r = infer_lit(v); break;
    case V_APP: r = type_of_app(v); break;
    case V_PROJ: r = proj_type(type_of(at(v).b), at(v).a, field(v), [&] { return at(v).b; }); break;
    case V_LAM: {   // the same row and values
      const u32 k = words(v);
#if VEC_WIDE
      if (LIKELY(k <= 8)) {
        const __m512i c = content(v, 2 * k);
        r = intern_cells((w & ~15u) | V_PILAM, c, 2 * k, vec::greatest(vec::behind_first(c)));
        break;
      }
#endif
      V newest = 0;
      for (u32 i = 0; i < 2 * k - 1; i++) newest = rest(v)[i] > newest ? rest(v)[i] : newest;
      u64 q[vec::AT_ONCE] = {};
      if (k <= vec::AT_ONCE) memcpy(q, &at(v).a, 8 * (size_t)k);
      r = intern((w & ~15u) | V_PILAM, k <= vec::AT_ONCE ? q : (const u64*)&at(v).a, k, newest);
      break;
    }
    case V_PI: {
      V* const save = fsp;
      u64 cx;
      V* t = open_frame(v, 0, &cx);
      r = type_pi<false>(at(v).a, t, cx);
      fsp = save;
      break;
    }
    case V_PILAM: {
      const u32 open0 = open_ty.n;
      V s1 = ensure_sort(type_of(dom(v)));
      V x = body_reads0(v) ? open_local(dom(v)) : PH;
      V s2 = ensure_sort(type_of(inst(v, x)));
      close_locals(open0);
      r = mk_sort(L.mk_imax(at(s1).a, at(s2).a));
      break;
    }
    default: fast_fail("no type");
  }
  if (!(at(v).ty & ID_MASK)) at(v).ty |= keep(v, r);
  return r;
}

// ---------------------------------------------------------------------------
// Types of rows.

#ifdef PLU_COUNT
// An experiment: what would be saved if a closed row that some worker has checked
// were not checked again? PLU_ONCE=1: rows without universe parameters; 2: also
// those with the same parameters of the declaration.
struct Once {
  std::atomic<u64>* t = nullptr;
  int mode = 0;
  Once() {
    if (const char* const s = getenv("PLU_ONCE")) mode = atoi(s);
    if (mode) t = (std::atomic<u64>*)calloc((size_t)1 << 24, 8);
  }
};
static Once g_once;
#endif

template <bool CHK> V FK::type_closed(u32 row, u32 sub) {
  const u64 key = under(row, sub);
  const Shut& s = shut_place(key);
  if (LIKELY(s.key == key && s.typ) && (!CHK || !(s.typ & UNCHECKED))) {
    count_hit();
    return s.typ & ID_MASK;
  }
#ifdef PLU_COUNT
  std::atomic<u64>* once = nullptr;
  u64 mine = 0;
  if (CHK && g_once.mode > ((G.nodes[row].w & F_LPARAM) != 0)) {
    mine = (u64)row << 1 | 1;
    if (G.nodes[row].w & F_LPARAM) mine = (mine ^ (u64)(uintptr_t)last_lps << 20) | 1;
    once = &g_once.t[mine * 0x9E3779B97F4A7C15ull >> 40];
    if (once->load(std::memory_order_relaxed) == mine) {
      const V r = type_miss<false>(row, no_frame(), sub);
      shut_take(row, sub).typ = r;
      return r;
    }
  }
#endif
  V r = type_miss<CHK>(row, no_frame(), sub);
  shut_take(row, sub).typ = CHK ? r : r | UNCHECKED;
#ifdef PLU_COUNT
  if (once) once->store(mine, std::memory_order_relaxed);
#endif
  return r;
}

template <> V FK::miss<FK::TYPE>(u32 row, const V* top, u64 cx) { return type_miss<false>(row, top, cx); }
template <> V FK::miss<FK::TYPE_CHECKED>(u32 row, const V* top, u64 cx) { return type_miss<true>(row, top, cx); }

template <bool CHK> V FK::type_open(u32 row, const V* top, u64 cx, vec::Kept& wait) {
  if (row_tag(row) == T_LAM) return type_lam<CHK>(row, top, cx);
  return cached<CHK ? TYPE_CHECKED : TYPE>(row, top, cx, wait);
}

template <bool CHK> NOINLINE V FK::typed(u32 row, const V* top, u64 cx) {
  vec::Kept wait;
  return type_row<CHK>(row, top, cx, wait);
}

template <bool CHK> V FK::type_miss(u32 row, const V* top, u64 cx) {
  FK_CHECK_STACK();
  tick();
  if (CHK) COUNT(st.checks);
  else COUNT(st.types);
  const Row& n = G.nodes[row];
  switch (n.w & 15u) {
    case T_APP: return type_app_call<CHK>(row, top, cx);
    case T_SORT: return mk_sort(L.succ(lvl(n.a, (u32)cx)));
    case T_NAT: case T_STR: case T_BYTES: return type_of(value(row, top, cx));
    case T_LAM: return type_lam<CHK>(row, top, cx);
    case T_PI: return type_pi<CHK>(row, top, cx);
    case T_LET: return type_let<CHK>(row, top, cx);
    case T_PROJ:
      return proj_type(typed<CHK>(n.c, top, cx), n.a, n.b, [&] { return value(n.c, top, cx); });
    case T_MDATA: return typed<CHK>(n.a, top, cx);
    default: fast_fail("unexpected row");
  }
}

template V FK::type_closed<false>(u32 row, u32 sub);
template V FK::type_open<false>(u32 row, const V* top, u64 cx, vec::Kept& wait);

static bool is_eager_reduce(u32 row) {
  // eagerReduce applied to its type and value
  if (row_tag(row) != T_APP) return false;
  row = G.nodes[row].a;
  if (row_tag(row) != T_APP) return false;
  row = G.nodes[row].a;
  return row_tag(row) == T_CONST && G.nodes[row].a == WK.eagerReduce;
}

FORCE_INLINE V FK::type_valued(u32 row, const V* top, u64 cx, V x, bool all) {
  const u32 ty = at(x).ty;
  if ((ty & TY_CHECKED) && all) {
    count_hit();
    return ty & ID_MASK;
  }
  if (all && row_tag(row) == T_APP) shown = x;
  const V A = typed<true>(row, top, cx);
  shown = 0;
  if (all && !(A & ~x & OPEN)) at(x).ty = (at(x).ty & ~(ID_MASK | TY_CHECKED)) | A | TY_CHECKED;
  return A;
}
FORCE_INLINE V FK::check_type(u32 row, const V* top, u64 cx, V* sort) {
  const u64 before = left_out;
  const V x = AS(FOR_BINDER, value(row, top, cx));
  const V s = ensure_sort(type_valued(row, top, cx, x, left_out == before));
  if (sort) *sort = s;
  return x;
}

// Check an argument against its binder's domain. Returns its value, or the
// placeholder if no later type mentions it. known: the value, if the value of
// the whole application is known and shows all of it.
// The function is part of type_app's loop; what is rare or long is not.
FORCE_INLINE V FK::check_arg(size_t row, const V* top, u64 cx, size_t dom_row, const V* dtop, u64 dcx, bool need, V known) {
  vec::Kept wait;
  const Row& n = G.nodes[row];
  const u32 t = n.w & 15u;
  V x, A;
  if (t == T_BVAR) {
    x = top[n.a];
    A = type_of(x);
  } else if (t == T_LAM) {
    return check_lam_arg(row, top, cx, dom_row, dtop, dcx, need, known);
  } else {
    bool all = false;
    u32 ty = 0;
    x = PH;
    if (known || need) {
      const u64 before = left_out;
#ifdef PLU_COUNT
      const For here(st.why, (u8)FOR_ARG);
      const For proof(st.why, !known && row_is_prop((u32)dom_row) == 1);
#endif
      x = known ? known : eval(row, top, cx);
      all = left_out == before;
      ty = at(x).ty;
    }
    if ((ty & TY_CHECKED) && all) {
      count_hit();
      A = ty & ID_MASK;
    } else {
      if (all && t == T_APP) shown = x;
      A = type_row<true>(row, top, cx, wait);
      shown = 0;
      if (all && !(A & ~x & OPEN)) at(x).ty = (at(x).ty & ~(ID_MASK | TY_CHECKED)) | A | TY_CHECKED;
    }
  }
  const V D = AS(FOR_DOMAIN, eval_as(dom_row, dtop, dcx, A));
  if (UNLIKELY(A != D)) match_arg(row, A, D);
  return x;
}
NOINLINE V FK::check_lam_arg(u32 row, const V* top, u64 cx, u32 dom_row, const V* dtop, u64 dcx, bool need, V known) {
  check_fun(row, top, cx, AS(FOR_DOMAIN, value(dom_row, dtop, dcx)));
  return known ? known : need ? AS(FOR_ARG, value(row, top, cx)) : PH;
}
// The type of an argument and its binder's domain are not the same value.
NOINLINE void FK::match_arg(u32 row, V A, V D) {
  bool ok;
  if (UNLIKELY(is_eager_reduce(row))) {
    const bool saved = eager_reduce;
    eager_reduce = true;
    ok = def_eq(A, D);
    eager_reduce = saved;
  } else {
    ok = def_eq(A, D);
  }
  if (!ok) fast_fail("application type mismatch");
}

static const u32 ARGS_INLINE = 24;

// (fun x : A => b) a, where the function reads far: check its body under a fresh
// local before substituting.
NOINLINE V FK::type_redex(u32 row, const V* top, u64 cx) {
  V* const save = fsp;
  const Row& b = G.nodes[G.nodes[row].a];
  ensure_sort(typed<true>(b.a, top, cx));
  const u32 open0 = open_ty.n;
  V* const outer = grow_frame(top, cx, 1);
  const bool used = reads0(b.b);
  const V* const t = vec::put_front(outer, used ? open_local(AS(FOR_BINDER, value(b.a, top, cx))) : PH);
  V B = typed<true>(b.b, t, cx + CELL);
  close_locals(open0);
  const bool dependent = used && is_open(B);
  vec::put_front(outer, check_arg(G.nodes[row].b, top, cx, b.a, top, cx, dependent, 0));
  if (dependent) B = typed<false>(b.b, t, cx + CELL);
  fsp = save;
  return B;
}
// The very same function for two arguments whose domain is the same closed row:
// one check does. Else 0.
NOINLINE V FK::type_twice(u32 lam, const V* top, u64 cx, V T) {
  const Row& first = G.nodes[at(T).a];
  const Row& second = G.nodes[first.b];
  if (node_tag(second.w) != T_PI || first.a != second.a || !closed_row(first.a) || !closed_row(second.b)) return 0;
  check_fun(lam, top, cx, dom(T));
  return AS(FOR_RESULT, value(second.b, no_frame(), at(T).w >> VSUB_SHIFT));
}

template <bool CHK> FORCE_INLINE V FK::type_app(size_t row, const V* top, u64 cx) {
  const V whole = CHK ? shown : 0;
  if (CHK) shown = 0;
  V* const save = fsp;
  // The rows of the arguments, last first.
  u32 small[ARGS_INLINE];
  u32* ar = small;
  u32 n = 0;
  size_t fn = row;
  while (row_tag(fn) == T_APP) {
    const u32 arg = G.nodes[fn].b;
    if (LIKELY(n < ARGS_INLINE)) small[n] = arg;
    G.nodes.fetch(arg);
    n++;
    fn = G.nodes[fn].a;
  }
  if (UNLIKELY(n > ARGS_INLINE)) {
    need_cells(n);
    fsp -= n;
    ar = fsp;
    u32 k = 0;
    for (u32 r = row; k < n; r = G.nodes[r].a) ar[k++] = G.nodes[r].b;
  }
  V* const mine = fsp;

  // An immediately applied lambda with a large frame need not become
  // a closure.
  if (CHK && n == 1 && row_tag(fn) == T_LAM && (node_sup(G.nodes[fn].w) & SUP_OVF)) return type_redex(row, top, cx);

  // The values of the arguments, last first as the rows are. There may be more
  // behind them: those that the value of the function has itself.
  DCHECK(!whole || (tag(whole) == V_APP && nargs(whole) >= n));
  const V* const vals = whole && tag(whole) == V_APP && nargs(whole) >= n ? rest(whole) : nullptr;
  V T = type_row<CHK>(fn, top, cx);
  // For f : A → A → B and the very same lambda in both positions, one
  // check suffices. Require the same domain row and no loose variables
  // in either A or B, so the two binders cannot change their meaning.
  if (CHK && n == 2 && ar[0] == ar[1] && row_tag(ar[0]) == T_LAM && tag(T) == V_PI) {
    if (const V r = type_twice(ar[0], top, cx, T)) {
      fsp = save;
      return r;
    }
  }
  u32 i = n;                  // the next argument is ar[i - 1]
  while (i) {
    T = ensure_pi(T);
    const bool lam = tag(T) == V_PILAM;
    const u32 want = lam ? (u32)T_LAM : (u32)T_PI;
    size_t row_t = at(T).a;
    u64 tcx;
    if (CHK) {
      // Open consecutive binders in the export. Every argument is checked
      // against its domain at the arguments before it.
      const V cod = at(T).cod;
      V* t = open_frame(T, i, &tcx);
      do {
        const Row& b = G.nodes[row_t];
        G.nodes.fetch(b.a);
        G.nodes.fetch(G.nodes[b.b].a);   // the next domain, if there is one
        t = vec::put_front(t, check_arg(ar[i - 1], top, cx, b.a, t, tcx, reads0(b.b), vals ? vals[i - 1] : 0));
        tcx += CELL;
        i--;
        row_t = b.b;
      } while (!cod && i && row_tag(row_t) == want);
      if (cod) T = cod;       // the same for every argument
      else T = AS(FOR_RESULT, lam ? type_row<false>(row_t, t, tcx) : eval(row_t, t, tcx));
    } else {
      if (V cod = at(T).cod) {
        T = cod;
        i--;
        continue;
      }
      // Only what the type that is left mentions gets a value.
      u32 k = 0;
      do {
        row_t = G.nodes[row_t].b;
        k++;
      } while (k < i && row_tag(row_t) == want);
      V* const t = vec::leave_front(open_frame(T, k, &tcx), k);
      i -= k;
      u64 m = reads(row_t);
      const bool far = m >> 63;
      if (k < 63) m &= (1ull << k) - 1;
      for (u32 j = 0; IN_DEBUG && j < k; j++) t[j] = PH;
      for (m &= ~(1ull << 63); m; m &= m - 1) {
        const u32 j = (u32)__builtin_ctzll(m);
        vec::put_at(t, j, AS(FOR_INFER, value(ar[i + j], top, cx)));
      }
      if (UNLIKELY(far && k > 63))
        for (u32 j = 63; j < k; j++) t[j] = AS(FOR_INFER, value(ar[i + j], top, cx));
      tcx += k * CELL;
      T = AS(FOR_INFER, lam ? typed<false>(row_t, t, tcx) : value(row_t, t, tcx));
    }
    fsp = mine;
  }
  fsp = save;
  return T;
}

template <bool CHK> NOINLINE V FK::type_app_call(u32 row, const V* top, u64 cx) { return type_app<CHK>(row, top, cx); }

// An open row whose type is not known to be right is nearly always an application.
template <> NOINLINE V FK::cached_miss<FK::TYPE_CHECKED>(u32 row, const V* top, u64 cx, Loose* e, const vec::Kept& wait) {
  V v;
  if (LIKELY(row_tag(row) == T_APP)) {
    FK_CHECK_STACK();
    tick();
    COUNT(st.checks);
    v = type_app_call<true>(row, top, cx);
  } else {
    v = type_miss<true>(row, top, cx);
  }
  const vec::Key key = vec::kept(wait);
  if (!vec::is_key(e->key, key)) vec::put_key(e->key, key);
  put_typ(e, v);
  return v;
}

// The type of a function's variable, which must be a type and equal to D, the
// domain of the function type that is asked for. D is known to be a type. If
// the row's value is the same and shows all of the row, the row is one too.
V FK::check_dom(u32 row, const V* top, u64 cx, V D) {
  const u64 before = left_out;
  const V A = AS(FOR_BINDER, eval_as(row, top, cx, D));
  if (A == D && left_out == before) return A;
  ensure_sort(type_valued(row, top, cx, A, left_out == before));
  if (!def_eq(A, D)) fast_fail("function type mismatch");
  return A;
}

template <bool CHK> V FK::type_lam(u32 row, const V* top, u64 cx) {
  const V p = mk_closure(V_PILAM, row, top, cx);
  if (!CHK || at(p).done) return p;
  FK_CHECK_STACK();
  tick();
  V* const save = fsp;
  const u32 open0 = open_ty.n;
  u32 depth = 0;
  for (u32 r = row; row_tag(r) == T_LAM; r = G.nodes[r].b) depth++;
  V* t = grow_frame(top, cx, depth);
  do {
    const Row& b = G.nodes[row];
    V x = PH;
    if (reads0(b.b)) x = open_local(check_type(b.a, t, cx));
    else ensure_sort(typed<true>(b.a, t, cx));
    t = vec::put_front(t, x);
    cx += CELL;
    row = b.b;
  } while (row_tag(row) == T_LAM);
  const V B = typed<true>(row, t, cx);
  close_locals(open0);
  fsp = save;
  // Putting an argument in the local's place leaves a closed type as it is.
  if (depth == 1 && !is_open(B)) at(p).cod = B;
  at(p).done = 1;
  return p;
}

template <bool CHK> V FK::type_pi(u32 row, const V* top, u64 cx) {
  FK_CHECK_STACK();
  V* const save = fsp;
  const u32 open0 = open_ty.n, base = stk.n;
  u32 depth = 0;
  for (u32 r = row; row_tag(r) == T_PI; r = G.nodes[r].b) depth++;
  V* t = grow_frame(top, cx, depth);
  V* const t0_ = t;
  const u64 cx0 = cx;
  const u32 row0 = row;
  do {
    const Row& b = G.nodes[row];
    V x = PH, s;
    if (CHK && reads0(b.b)) {
      const V A = check_type(b.a, t, cx, &s);
      stk.push(at(s).a);
      x = open_local(A);
    } else {
      if (CHK) stk.push(at(ensure_sort(typed<true>(b.a, t, cx))).a);
      if (reads0(b.b)) x = open_local(AS(FOR_BINDER, value(b.a, t, cx)));
    }
    t = vec::put_front(t, x);
    cx += CELL;
    row = b.b;
  } while (row_tag(row) == T_PI);
  Lv l = at(ensure_sort(typed<CHK>(row, t, cx))).a;
  if (CHK) {
    while (stk.n > base) l = L.mk_imax(stk.pop(), l);
  } else if (l != L.zero) {
    // Into a proposition, the domains' universes do not matter; else from the
    // innermost out. The frame of an outer binder is the end of the inner's.
    for (u32 r = row0, k = 0; k < depth; k++) {
      stk.push(G.nodes[r].a);
      r = G.nodes[r].b;
    }
    for (u32 k = depth; k-- > 0;) {
      const u32 d = stk.pop();
      l = L.mk_imax(at(ensure_sort(typed<false>(d, t0_ - k, cx0 + k * CELL))).a, l);
    }
  }
  close_locals(open0);
  fsp = save;
  return mk_sort(l);
}

void FK::check_let(u32 row, const V* top, u64 cx) {
  const Row& n = G.nodes[row];
  const V D = check_type(n.a, top, cx);
  if (row_tag(n.b) == T_LAM) {
    check_fun(n.b, top, cx, D);
    return;
  }
  const V A = typed<true>(n.b, top, cx);
  if (A != D && !def_eq(A, D)) fast_fail("let value type mismatch");
}

// A check with a fresh variable could get stuck on a call that needs
// a particular value. Try only nondependent calls whose open arguments
// are the previous value itself.
bool FK::simple_step(u32 row) {
  if (row_tag(row) != T_APP || node_sup(G.nodes[row].w) != 1) return false;
  u32 k = 0;
  do {
    const Row& a = G.nodes[row];
    if (!closed_row(a.b) && row_tag(a.b) != T_BVAR) return false;
    row = a.a;
    k++;
  } while (row_tag(row) == T_APP);
  if (row_tag(row) != T_CONST) return false;
  const Decl* d = find(G.nodes[row].a);
  if (!d) return false;
  u32 ty = d->type;
  for (u32 i = 0; i < k; ++i) {
    if (row_tag(ty) != T_PI) return false;
    ty = G.nodes[ty].b;
    if (!closed_row(ty)) return false;
  }
  return true;
}

template <bool CHK> V* FK::enter_lets(u32& row, const V* top, u64& cx) {
  u32 depth = 0;
  for (u32 r = row; row_tag(r) == T_LET; r = G.nodes[r].c) depth++;
  V* t = grow_frame(top, cx, depth);
  do {
    const Row& n = G.nodes[row];
    if (CHK) check_let(row, t, cx);
    const V x = AS(FOR_LET, reads0(n.c) ? value(n.b, t, cx) : PH);
    t = vec::put_front(t, x);
    cx += CELL;
    row = n.c;
    if (!CHK || depth < 4 || row_tag(row) != T_LET) continue;
    auto same = [&](u32 r) {
      const Row& b = G.nodes[r];
      return (b.w & 15u) == T_LET && b.a == n.a && b.b == n.b;
    };
    if (!same(row) || !same(G.nodes[row].c) || !closed_row(n.a) || !simple_step(n.b)) continue;
    // The previous let gave us a value of the closed type T. Check
    // the repeated body at a fresh z : T. Since only z occurs free,
    // substitution gives a derivation at every step.
    const u32 before = open_ty.n;
    V arg[2 + SPARE];
    vec::put_two(arg, open_local(AS(FOR_BINDER, value(n.a, t, cx))), PH);
    check_let(row, arg, CELL | (u32)cx);
    close_locals(before);
    do {
      // Keep each value for the rest of the term, including uses of
      // intermediate results. Avoid filling the cache with each step.
      row = G.nodes[row].c;
      t = vec::put_front(t, reads0(row) ? eval_miss(n.b, t, cx) : PH);
      cx += CELL;
    } while (same(row));
  } while (row_tag(row) == T_LET);
  return t;
}

template <bool CHK> V FK::type_let(u32 row, const V* top, u64 cx) {
  V* const save = fsp;
  V* t = enter_lets<CHK>(row, top, cx);
  const V r = typed<CHK>(row, t, cx);
  fsp = save;
  return r;
}

void FK::check_row(u32 row, const V* top, u64 cx, V type) {
  const u32 t = row_tag(row);
  if (t == T_LAM) {
    check_fun(row, top, cx, type);
    return;
  }
  if (t == T_LET) {
    V* const save = fsp;
    V* f = enter_lets<true>(row, top, cx);
    check_row(row, f, cx, type);
    fsp = save;
    return;
  }
  const V A = typed<true>(row, top, cx);
  if (A != type && !def_eq(A, type)) fast_fail("type mismatch");
}

void FK::check_fun(u32 row, const V* top, u64 cx, V type) {
  FK_CHECK_STACK();
  tick();
  // As in cached_more, defer copying wide frames until a second visit.
  const bool cache = !(G.nodes[row].hi & HI_MORE) || tag(type) != V_PI || seen_wide(row, false);
  const V p = cache ? mk_closure(V_PILAM, row, top, cx) : 0;
  if (!p || !at(p).done) {
    const V W = is_pi(type) ? type : whnf(type);
    if (tag(W) == V_PI) {
      // Both through their binders, each with its own frame.
      V* const save = fsp;
      const u32 open0 = open_ty.n;
      u32 depth = 0;
      u32 tr = at(W).a;
      for (u32 r = row, q = tr; row_tag(r) == T_LAM && row_tag(q) == T_PI; r = G.nodes[r].b, q = G.nodes[q].b) depth++;
      V* f = grow_frame(top, cx, depth);
      u64 tcx;
      V* t = open_frame(W, depth, &tcx);
      for (u32 k = 0; k < depth; k++) {
        const Row& b = G.nodes[row];
        const Row& e = G.nodes[tr];
        const V A = check_dom(b.a, f, cx, AS(FOR_BINDER, value(e.a, t, tcx)));
        const V x = reads0(b.b) || reads0(e.b) ? open_local(A) : PH;
        f = vec::put_front(f, x);
        t = vec::put_front(t, x);
        cx += CELL;
        tcx += CELL;
        row = b.b;
        tr = e.b;
      }
      const V expected = AS(FOR_RESULT, value(tr, t, tcx));
      fsp = f;  // the type's frame is dead, the body can extend f in place
      check_row(row, f, cx, expected);
      close_locals(open0);
      fsp = save;
      if (p) {
        at(p).done = 1;
        put_eq(p, type);
      }
      return;
    }
    type_lam<true>(row, top, cx);
  }
  if (!def_eq(p, type)) fast_fail("function type mismatch");
}

// ---------------------------------------------------------------------------
// Definitional equality.

bool FK::def_eq(V a, V b) {
  if (a == b) return true;
  if (spent()) return false;
  bool r = def_eq_core(a, b);
  if (r) put_eq(a, b);
  return r;
}

bool FK::known_eq(V a, V b) {
  const u64 k = pair_key(a, b);
  if (eq_last[spot(k, drop.equal)] == k) return true;
  if (LIKELY(steps < EQ_ALL)) return false;
  return eq_yes[((a | b) & OPEN) != 0].has(k);
}
void FK::put_eq(V a, V b) {
  const u64 k = pair_key(a, b);
  eq_last[spot(k, drop.equal)] = k;
  if (UNLIKELY(steps >= EQ_ALL)) eq_yes[((a | b) & OPEN) != 0].put(k, 1);
}

// Does the row find the same in both frames?
bool FK::same_reads(u32 ra, const V* ta, u64 ca, u32 rb, const V* tb, u64 cb) {
  if ((G.nodes[ra].w & F_LPARAM) && (u32)ca != (u32)cb) return false;
  u64 m = reads(ra), k = reads(rb);
  if ((m | k) >> 63) return false;
  for (; m; m &= m - 1, k &= k - 1) {
    if (ta[__builtin_ctzll(m)] != tb[__builtin_ctzll(k)]) return false;
  }
  return true;
}

// Two functions or two function types: domain by domain, then what is inside
// at the same locals.
bool FK::def_eq_binding(V a, V b) {
  FK_CHECK_STACK();
  const V da = dom(a), db = dom(b);
  if (da != db && !def_eq(da, db)) return false;
  const u32 open0 = open_ty.n;
  if (tag(a) == V_PILAM || tag(b) == V_PILAM) {
    const V x = body_reads0(a) || body_reads0(b) ? open_local(db) : PH;
    const V ba = inst(a, x), bb = inst(b, x);
    const bool r = def_eq(ba, bb);
    close_locals(open0);
    return r;
  }
  const u32 want = tag(a) == V_LAM ? (u32)T_LAM : (u32)T_PI;
  u32 ra = at(a).a, rb = at(b).a, depth = 0;
  for (u32 x = ra, y = rb; row_tag(x) == want && row_tag(y) == want; x = G.nodes[x].b, y = G.nodes[y].b) depth++;
  V* const save = fsp;
  u64 ca, cb;
  V* ta = open_frame(a, depth, &ca);
  V* tb = open_frame(b, depth, &cb);
  bool r = false;
  V d = db;
  for (u32 k = 1;; k++) {
    const Row& x = G.nodes[ra];
    const Row& y = G.nodes[rb];
    const V l = reads0(x.b) || reads0(y.b) ? open_local(d) : PH;
    ta = vec::put_front(ta, l);
    tb = vec::put_front(tb, l);
    ca += CELL;
    cb += CELL;
    ra = x.b;
    rb = y.b;
    if (first_copy(ra) == first_copy(rb) && same_reads(ra, ta, ca, rb, tb, cb)) {
      r = true;
      break;
    }
    if (k == depth) {
      const V ba = AS(FOR_SIDES, value(ra, ta, ca)), bb = AS(FOR_SIDES, value(rb, tb, cb));
      r = def_eq(ba, bb);
      break;
    }
    const V dx = AS(FOR_SIDES, value(G.nodes[ra].a, ta, ca));
    d = AS(FOR_SIDES, value(G.nodes[rb].a, tb, cb));
    if (dx != d && !def_eq(dx, d)) break;
  }
  close_locals(open0);
  fsp = save;
  return r;
}

bool FK::def_eq_levels(u32 l1, u32 l2) {
  if (l1 == l2) return true;
  u32 n = LP[l1];
  if (n != LP[l2]) return false;
  for (u32 i = 0; i < n; i++) {
    if (!L.is_equiv(LP[l1 + 1 + i], LP[l2 + 1 + i])) return false;
  }
  return true;
}

static FORCE_INLINE bool is_lit_tag(u32 t) { return t == V_NAT || t == V_STR || t == V_BYTES; }

int FK::quick(V a, V b) {
  if (a == b) return Q_TRUE;
  if (known_eq(a, b)) return Q_TRUE;
  u32 ta = tag(a), tb = tag(b);
  if (ta == V_PILAM) ta = V_PI;
  if (tb == V_PILAM) tb = V_PI;
  if (ta == tb) {
    switch (ta) {
      case V_LAM: case V_PI: return def_eq_binding(a, b) ? Q_TRUE : Q_FALSE;
      case V_SORT: return L.is_equiv(at(a).a, at(b).a) ? Q_TRUE : Q_FALSE;
      case V_NAT: case V_STR: case V_BYTES: return Q_FALSE;   // equal literals have equal ids
      default: break;
    }
  } else if (is_lit_tag(ta) && is_lit_tag(tb)) {
    return Q_FALSE;   // literals of different kinds
  }
  return Q_UNDEF;
}

// Lean compares the last arguments first.
bool FK::def_eq_args(V a, V b) {
  const u32 n = nargs(a);
  if (n != nargs(b)) return false;
  const V* x = rest(a);
  const V* y = rest(b);
  const u64 skip = skip_args(a);
  for (u32 i = 0; i < n; i++) {
    if (x[i] == y[i] || skipped(skip, n, i)) continue;
    if (!def_eq(x[i], y[i])) return false;
  }
  return true;
}

bool FK::same_call(V a, V b) const {
  if (tag(a) != V_APP || at(a).w != at(b).w) return false;
  const Val& f = at(at(a).a);
  const Val& g = at(at(b).a);
  const u32 tf = f.w & 15u;
  if (at(a).a == at(b).a) return true;
  if (f.w != g.w) return false;
  if (tf == V_CONST) return f.a == g.a;
  // f.i a and g.i b: worth a look if f and g are the same call in turn.
  if (tf == V_PROJ) return f.a == g.a && same_call(f.b, g.b);
  return false;
}

bool FK::may_reduce(V h) const {
  switch (tag(h)) {
    case V_LOCAL: return false;
    case V_CONST: {
      const Decl* d = decl_of(h);
      return !d || d->kind == DK_DEF || d->kind == DK_REC || d->kind == DK_QUOT;
    }
    default: return true;
  }
}

bool FK::def_eq_heads(V f, V g) {
  if (f == g) return true;
  return tag(f) == V_CONST ? def_eq_levels(at(f).b, at(g).b) : def_eq(f, g);
}

bool FK::def_eq_call(V a, V b) { return def_eq_heads(at(a).a, at(b).a) && def_eq_args(a, b); }

// Two products of the same factors by instances that were found on different
// ways: what costs is the instances, and they come back with every product.
// So the pair of arguments that used the budget up is remembered with what it
// had, and is not tried again on less.
bool FK::guess_args(V a, V b) {
  const u32 n = nargs(a);
  const u64 skip = skip_args(a);
  for (u32 i = 0; i < n; i++) {
    const V x = rest(a)[i], y = rest(b)[i];
    if (x == y || skipped(skip, n, i)) continue;
    const u64 pk = pair_key(x, y);
    if (eq_out.count) {
      if (u32* had = eq_out.find(pk))
        if (*had >= step_stop - steps) {
          cut = true;
          return false;
        }
    }
    const u64 from = steps;
    if (def_eq(x, y)) continue;
    if (spent()) {
      u64 k = steps - from;
      eq_out.put(pk, k > 0xFFFFFFFFull ? 0xFFFFFFFFu : (u32)k);
    }
    return false;
  }
  return true;
}

// Run the comparison f on a budget: this one, or if it is 0 what the work done
// so far has earned. Its answer is 1 or 0; -1 says that the budget did not
// suffice, now or at an earlier try for the same key. A guess within a guess
// runs on the budget of the outer one.
template <class F> int FK::guess(u64 key, u64 budget, F&& f) {
  if (probing) return f() ? 1 : 0;
  if (!budget) budget = probe.next(steps);
  if (eq_out.count) {
    if (u32* had = eq_out.find(key))
      if (*had >= budget) return -1;
  }
  st.probes++;
  const u64 from = steps, hard0 = step_hard;
  const u32 stk0 = stk.n, open0 = open_ty.n;
  V* const fsp0 = fsp;
  const bool eager0 = eager_reduce;
  COUNTING(const Purposes::State why0 = st.why.state();)
  if (budget < step_limit - steps) step_stop = steps + budget;
  if (budget + WHNF_SLACK < step_hard - steps) step_hard = steps + budget + WHNF_SLACK;
  probing = true;
  cut = false;
  int r = -1;
  if (attempt(run_out, [&] { r = f() ? 1 : cut || spent() ? -1 : 0; })) {
    // What was found out on the way stands: every fact is noted when it is
    // complete. Only the work in progress is dropped.
    stk.n = stk0;
    fsp = fsp0;
    close_locals(open0);
    eager_reduce = eager0;
    COUNTING(st.why.back_to(why0);)
    st.thrown++;
  }
  probing = false;
  step_stop = ~0ull;
  step_hard = hard0;
  if (r >= 0 || cut) {
    probe.ended(steps - from);
  } else {
    probe.ran_out(steps - from);
    st.probes_out++;
    st.probe_lost += steps - from;
    // Worth another try only on a much larger budget.
    eq_out.put(key, budget >= 0x7FFFFFFFull ? 0xFFFFFFFFu : (u32)budget * 2);
  }
  return r;
}

int FK::probe_call(V a, V b, u64 budget) {
  u64 pk = pair_key(a, b);
  if (eq_no.count && eq_no.has(pk)) return 0;
  // Where nothing can reduce there is no other way, so nothing to save.
  int r = probing || !may_reduce(at(a).a)
              ? def_eq_call(a, b)
              : guess(pk, budget, [&] { return def_eq_heads(at(a).a, at(b).a) && guess_args(a, b); });
  if (r == 0 && !spent()) eq_no.put(pk, 1);
  return r;
}

bool FK::def_eq_app(V a, V b) {
  if (tag(a) != V_APP || at(a).w != at(b).w) return false;
  if (eq_no.count && eq_no.has(pair_key(a, b))) return false;
  if (!def_eq(at(a).a, at(b).a)) return false;
  const u32 n = nargs(a);
  const u64 skip = is_const(at(b).a, at(at(a).a).a) ? skip_args(a) : 0;
  for (u32 i = n; i-- > 0;) {
    if (!skipped(skip, n, i) && !def_eq(rest(a)[i], rest(b)[i])) return false;
  }
  return true;
}

int FK::proof_irrel(V a, V b) {
  const int ka = known_proof(a);
  if (ka == Q_FALSE) return Q_UNDEF;
  if (ka == Q_UNDEF) {
    // Of terms that are equal both are proofs or none is.
    const int kb = known_proof(b);
    if (kb == Q_FALSE || (kb == Q_UNDEF && !is_proof(a))) return Q_UNDEF;
  }
  return def_eq(type_of(a), type_of(b)) ? Q_TRUE : Q_FALSE;
}

bool FK::try_unfold_proj_app(V e, V* out) {
  if (tag(head(e)) == V_PROJ) {
    V e_new = whnf_core(e);
    if (e_new != e) {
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

bool FK::can_step(V v) { return tag(head(v)) == V_PROJ ? whnf_core(v) != v : is_delta(v) != nullptr; }

V FK::step(V v) {
  V u;
  if (tag(head(v)) == V_PROJ) return whnf_core(v);
  unfold(v, &u);
  return whnf_core(u, true);
}

// A step, or if `far` all of them, unless it takes long: 1, or -1 when the
// budget did not suffice.
int FK::step_on_budget(V v, V* out, u64 budget, bool far) {
  V u = v;
  // The structure that a field is of may take long to reduce.
  const bool field = !far && !at(v).unf && is_field_call(v);
  if (!far && !field) {
    unfold(v, &u);
    switch (tag(u)) {
      case V_APP: case V_PROJ: break;
      default: *out = u; return 1;
    }
    if (V m = at(u).corec) {
      *out = m;
      return 1;
    }
  }
  auto go = [&] {
    if (field) unfold(v, &u);
    *out = far ? whnf(u) : whnf_core(u, true);
  };
  if (probing) {   // on that budget
    go();
    return 1;
  }
  const u64 hard0 = step_hard;
  const u32 stk0 = stk.n, open0 = open_ty.n;
  V* const fsp0 = fsp;
  const bool eager0 = eager_reduce;
  COUNTING(const Purposes::State why0 = st.why.state();)
  if (budget < step_hard - steps) step_hard = steps + budget;
  int r = 1;
  if (attempt(run_out, go)) {
    r = -1;
    stk.n = stk0;
    fsp = fsp0;
    close_locals(open0);
    eager_reduce = eager0;
    COUNTING(st.why.back_to(why0);)
    st.waited++;
  }
  step_hard = hard0;
  return r;
}

// The same whatever it takes. But that may be for ever, as with a recursion on
// a large number, where Lean never gets to: it compares the arguments of two
// calls before it unfolds them, whatever that takes. So while this is not
// settled for an earlier pair, it and the step get more and more by turns.
// True if that pair is equal, and with it what the two have become.
bool FK::step_or_settle(V v, V* out, bool far, Unsettled& pair) {
  for (u64 budget = WHNF_WAIT; pair.t && !probing && budget < step_limit / 64;) {
    if (step_on_budget(v, out, budget, far) == 1) return false;
    budget *= 8;
    const int r = probe_call(pair.t, pair.s, budget);
    if (r == 1) return true;
    if (r == 0) pair.t = 0;
  }
  *out = far ? whnf(v) : step(v);
  return false;
}

// Is the closed v this constructor of Bool? The evaluator of closed.cpp keeps
// no results, and only what it still needs of the values: that is much faster
// where a computation goes through very many or very large ones, and hopeless
// where it comes back to the same again and again. Nobody can say beforehand. So
// it and the ordinary reduction have longer and longer turns. In what people
// prove the latter wins nearly always, and gets most of the time. False if v is
// something else, or if this evaluator is of no use.
bool FK::decide(V v, u32 expected) {
  for (u64 budget = 1u << 13;; budget *= 4) {
    const int r = closed_bool(v, expected, budget);
    if (r >= 0) return r == 1;
    if (steps >= step_limit) return false;
    V x;
    if (step_on_budget(v, &x, 8 * budget, true) == 1) return is_const0(x, expected);
  }
}

FK::Status FK::lazy_delta_step(V& t_n, V& s_n, Unsettled& pair) {
  const Decl* d_t = is_delta(t_n);
  const Decl* d_s = is_delta(s_n);
  if (!d_t && !d_s) return ST_UNKNOWN;
  if (d_t && !d_s) {
    // If s_n is a projection application, unfold that instead.
    V s_new;
    if (try_unfold_proj_app(s_n, &s_new)) {
      s_n = s_new;
    } else {
      // s_n is as far as it goes, and nothing on t_n's way there can be equal
      // to it before t_n has got as far.
      if (step_or_settle(t_n, &t_n, true, pair)) return ST_EQUAL;
    }
  } else if (!d_t && d_s) {
    V t_new;
    if (try_unfold_proj_app(t_n, &t_new)) {
      t_n = t_new;
    } else {
      if (step_or_settle(s_n, &s_n, true, pair)) return ST_EQUAL;
    }
  } else {
    int c = compare_hints(d_t, d_s);
    if (c < 0) {
      if (step_or_settle(t_n, &t_n, false, pair)) return ST_EQUAL;
    } else if (c > 0) {
      if (step_or_settle(s_n, &s_n, false, pair)) return ST_EQUAL;
    } else {
      if (tag(t_n) == V_APP && tag(s_n) == V_APP && d_t == d_s && d_t->hint == HINT_REGULAR) {
        // Same head: equal arguments settle it without unfolding.
        if (same_call(t_n, s_n)) {
          const int r = probe_call(t_n, s_n);
          if (r == 1) return ST_EQUAL;
          if (r < 0) pair = {t_n, s_n};
        }
        if (spent()) return ST_DIFF;
      }
      // Both sides. What takes long waits: the other may meanwhile become
      // what this one is.
      const V t0 = t_n, s0 = s_n;
      V x;
      const int done_t = step_on_budget(t_n, &x, WHNF_WAIT, false);
      if (done_t == 1) {
        t_n = x;
        if (t_n == s0) return ST_EQUAL;
      }
      const int done_s = step_on_budget(s_n, &x, WHNF_WAIT, false);
      if (done_s == 1) {
        s_n = x;
        if (s_n == t0) return ST_EQUAL;
      }
      if (done_t != 1 && step_or_settle(t0, &t_n, false, pair)) return ST_EQUAL;
      if (done_s != 1 && step_or_settle(s0, &s_n, false, pair)) return ST_EQUAL;
    }
  }
  switch (quick(t_n, s_n)) {
    case Q_TRUE: return ST_EQUAL;
    case Q_FALSE: return ST_DIFF;
    default: return ST_CONTINUE;
  }
}

bool FK::is_nat_succ(V v, V* pred) {
  if (tag(v) == V_NAT) {
    if (nat_small(v)) {
      u64 x = nat_u64(v);
      if (x != 0) {
        *pred = mk_nat(x - 1);
        return true;
      }
    } else {
      Arena::Mark mark = arena.mark();
      u32 before = bigs.n;
      *pred = mk_nat_bn(bn_pred(arena, bigs[at(v).a]));
      if (bigs.n == before) arena.release_to(mark);
      return true;
    }
  }
  if (nargs(v) == 1 && is_const0(at(v).a, WK.Nat_succ)) {
    *pred = rest(v)[0];
    return true;
  }
  return false;
}

// Compare (x + m) + n, or more such sums within each other, with x + k, but do
// not evaluate x. For concrete offsets with m + n = k, the two checked equations
// for Nat.add give the same string of successors on x.
bool FK::same_sum(V nested, V flat) {
  const V add = head(flat);
  const V x = rest(flat)[1];
  V inner = rest(nested)[1], sum = rest(nested)[0];
  // Expose an inner addition through instance projections such as HAdd.
  for (u32 i = 0; i < 24 && !spent(); i++) {
    if (inner == x || nargs(inner) < 2) return false;
    if (head(inner) != add || nargs(inner) != 2) {
      if (!can_step(inner)) return false;
      inner = step(inner);
      continue;
    }
    if (!reduce_nat(mk_app2(add, rest(inner)[0], sum), &sum)) return false;
    inner = rest(inner)[1];
    if (inner == x) {
      V total = whnf(rest(flat)[0]);
      return sum == total || (is_nat_zero(sum) && is_nat_zero(total));
    }
  }
  return false;
}

int FK::def_eq_offset(V t, V s) {
  if (!P.nat_ok) return Q_UNDEF;
  if (is_nat_zero(t) && is_nat_zero(s)) return Q_TRUE;
  if (is_nat_op(t) && is_const0(at(t).a, WK.Nat_add) && nargs(s) == 2 && at(s).a == at(t).a &&
      rest(t)[1] != rest(s)[1] && (nargs(rest(t)[1]) >= 2 || nargs(rest(s)[1]) >= 2)) {
    if (guess(pair_key(t, s), 0, [&] { return same_sum(t, s) || same_sum(s, t); }) == 1) return Q_TRUE;
  }
  V pred_t, pred_s;
  if (!is_nat_succ(t, &pred_t)) return Q_UNDEF;
  if (!is_nat_succ(s, &pred_s)) return Q_UNDEF;
  return def_eq_core(pred_t, pred_s) ? Q_TRUE : Q_FALSE;
}

int FK::lazy_delta(V& t_n, V& s_n, Unsettled pair) {
  // What the two sides were before their last steps. Each side stays equal to
  // all it has been, so meeting an earlier form of the other settles it.
  V was_t[4] = {0, 0, 0, 0}, was_s[4] = {0, 0, 0, 0};
  u32 nt = 0, ns = 0;
  for (;;) {
    tick();
    if (spent()) return Q_FALSE;
    int r = def_eq_offset(t_n, s_n);
    if (r != Q_UNDEF) return r;
    const V t0 = t_n, s0 = s_n;
    if ((!is_open(t_n) && !is_open(s_n)) || eager_reduce) {
      // Computing a number can be any amount of work. While only one side is
      // such a computation, the other is unfolded first: it may turn out to be
      // the same one.
      bool ot = is_nat_op(t_n), os = is_nat_op(s_n);
      if (!eager_reduce && ot != os && can_step(ot ? s_n : t_n)) {
        if (ot) s_n = step(s_n);
        else t_n = step(t_n);
        int q = quick(t_n, s_n);
        if (q != Q_UNDEF) return q;
        goto stepped;
      }
      if (ot && os && same_call(t_n, s_n) && probe_call(t_n, s_n) == 1) return Q_TRUE;
      V v;
      if (reduce_nat(t_n, &v)) return def_eq_core(v, s_n) ? Q_TRUE : Q_FALSE;
      if (reduce_nat(s_n, &v)) return def_eq_core(t_n, v) ? Q_TRUE : Q_FALSE;
    }
    switch (lazy_delta_step(t_n, s_n, pair)) {
      case ST_CONTINUE: break;
      case ST_UNKNOWN: return Q_UNDEF;
      case ST_EQUAL: return Q_TRUE;
      case ST_DIFF: return Q_FALSE;
    }
  stepped:
    if (t_n != t0) {
      was_t[nt++ & 3] = t0;
      if (t_n == was_s[0] || t_n == was_s[1] || t_n == was_s[2] || t_n == was_s[3]) return Q_TRUE;
    }
    if (s_n != s0) {
      was_s[ns++ & 3] = s0;
      if (s_n == was_t[0] || s_n == was_t[1] || s_n == was_t[2] || s_n == was_t[3]) return Q_TRUE;
    }
  }
}

// t_n.idx =?= s_n.idx, unfolding the two structures lazily.
bool FK::lazy_delta_proj(V t_n, V s_n, u32 sname, u32 idx) {
  Unsettled pair;
  for (;;) {
    tick();
    if (spent()) return false;
    switch (lazy_delta_step(t_n, s_n, pair)) {
      case ST_CONTINUE: break;
      case ST_EQUAL: return true;
      case ST_UNKNOWN:
      case ST_DIFF: {
        if (idx != 0xFFFFFFFFu) {
          V t, s;
          if (reduce_proj_core(t_n, sname, idx, &t)) {
            if (reduce_proj_core(s_n, sname, idx, &s)) return def_eq_core(t, s);
          }
        }
        return def_eq_core(t_n, s_n);
      }
    }
  }
}

// A recursor short of its major premise, on a type with eta or K: give it
// variables up to the major premise; if it then computes, compare t given
// the same variables with the result.
bool FK::try_eta_rec(V t, V s, int* res) {
  V s_fn = head(s);
  if (tag(s_fn) != V_CONST) return false;
  const Decl* s_info = decl_of(s_fn);
  if (!s_info) fast_fail("unknown constant");
  if (s_info->kind != DK_REC) return false;
  u32 na = nargs(s);
  u64 major_idx = (u64)s_info->n1 + s_info->n3 + s_info->n4 + s_info->n2;
  if (na > major_idx) return false;
  if (!(s_info->flags & RF_K)) {
    u32 mi = major_induct(s_info);
    if (mi == NONE) fast_fail("recursor type has no major premise");
    const Decl* id = get(mi);
    if (!(id->kind == DK_INDUCT && (id->flags & IF_ETA))) return false;
  }
  u64 n_exps = major_idx + 1 - na;
  if (n_exps > MAX_FIELDS) fast_fail("too many arguments");
  V s_type = whnf(type_of(s));
  const u32 base = stk.n, open0 = open_ty.n;
  bool ok = true;
  for (u64 i = 0; i < n_exps; i++) {
    if (!is_pi(s_type)) {
      ok = false;
      break;
    }
    V x = open_local(dom(s_type));
    stk.push(x);
    s_type = whnf(inst(s_type, x));
  }
  bool applied = false;
  if (ok) {
    V app = mk_app_fwd(s, stk.d + base, (u32)n_exps);
    V r;
    if (ind_reduce(app, false, &r)) {
      V tx = mk_app_fwd(t, stk.d + base, (u32)n_exps);
      *res = def_eq(tx, r) ? 1 : 0;
      applied = true;
    }
  }
  stk.n = base;
  close_locals(open0);
  return applied;
}

// (fun x : A => B) =?= s, by eta-expanding s
bool FK::try_eta(V t, V s) {
  if (tag(t) == V_LAM && tag(s) != V_LAM) {
    V s_type = whnf(type_of(s));
    if (!is_pi(s_type)) return false;
    V d1 = dom(t), d2 = dom(s_type);
    if (d1 != d2 && !def_eq(d1, d2)) return false;
    const u32 open0 = open_ty.n;
    V x = open_local(d2);
    V bt = inst(t, x);
    V bs = mk_app1(s, x);
    bool r = def_eq(bt, bs);
    close_locals(open0);
    return r;
  }
  if (format >= 32) {
    int res = 0;
    if (try_eta_rec(t, s, &res)) return res != 0;
  }
  return false;
}

// s is `mk t.1 ... t.n`
bool FK::try_eta_struct(V t, V s) {
  V sf = head(s);
  if (tag(sf) != V_CONST) return false;
  const Decl* sf_info = decl_of(sf);
  if (!sf_info) fast_fail("unknown constant");
  if (sf_info->kind != DK_CTOR) return false;
  u32 induct = sf_info->n1;
  {
    const Decl* id = get(induct);
    if (!(id->kind == DK_INDUCT && (id->flags & IF_ETA))) return false;
  }
  V t_type = type_of(t);
  V s_type = type_of(s);
  if (!def_eq(t_type, s_type)) return false;
  u64 num_ctor_args = (u64)sf_info->n3 + sf_info->n4;
  u32 nparams = sf_info->n3;
  const u32 open0 = open_ty.n;
  if (nargs(s) < num_ctor_args) {
    // s is a constructor application, so its type is already a telescope.
    const u32 base = stk.n;
    while (is_pi(s_type)) {
      V x = open_local(dom(s_type));
      stk.push(x);
      s_type = inst(s_type, x);
    }
    t = mk_app_fwd(t, stk.d + base, stk.n - base);
    s = mk_app_fwd(s, stk.d + base, stk.n - base);
    stk.n = base;
  }
  bool r = true;
  u32 ns = nargs(s);
  // Fields that are proofs prove the same: t and s have the same type, and the
  // fields before, which the proposition may mention, are equal by then.
  const u64 skip = ns ? skip_args(s) : 0;
  for (u32 i = nparams; i < ns; i++) {
    if (skipped(skip, ns, ns - 1 - i)) continue;
    V proj = mk_proj(induct, i - nparams, t);
    if (!def_eq(proj, arg(s, i))) {
      r = false;
      break;
    }
  }
  close_locals(open0);
  return r;
}

// Lean 4.37: a string literal against `String.ofList l`
int FK::try_string_lit(V t, V s) {
  if (tag(t) == V_STR && nargs(s) == 1 && is_const0(at(s).a, WK.String_ofList))
    return def_eq_core(whnf(string_lit_to_ctor(t)), s) ? Q_TRUE : Q_FALSE;
  return Q_UNDEF;
}

bool FK::is_unit_like(V t) {
  GenMap& known = unit_like[is_open(t)];
  if (u32* hit = known.find(t)) return *hit != 0;
  bool r = is_unit_like_core(t);
  known.put(t, r ? 1 : 0);
  return r;
}

// A type `A1 -> ... -> An -> I As` where I is a structure with eta whose
// fields are all propositions or unit-like in turn.
bool FK::is_unit_like_core(V t) {
  FK_CHECK_STACK();
  const u32 open0 = open_ty.n;
  bool result = false;
  V I = whnf(t);
  while (is_pi(I)) {
    V x = open_local(dom(I));
    I = whnf(inst(I, x));
  }
  do {
    V Ih = head(I);
    if (tag(Ih) != V_CONST) break;
    const Decl* I_info = get(at(Ih).a);
    if (!(I_info->kind == DK_INDUCT && (I_info->flags & IF_ETA))) break;
    const u32* ctors = I_info->ext + 1 + I_info->ext[0];
    if (ctors[0] == 0) fast_fail("structure without a constructor");
    const Decl* ctor = get(ctors[1]);
    if (ctor->kind != DK_CTOR) fast_fail("constructor expected");
    u32 list = at(Ih).b;
    if (LP[list] != ctor->nlp) fast_fail("universe level count mismatch");
    need_closed(ctor->type);
    // The constructor's type at the type's arguments: its first binders, as written.
    const u32 na = nargs(I);
    u32 row = ctor->type;
    for (u32 i = 0; i < na; i++) {
      if (row_tag(row) != T_PI) fast_fail("constructor type lacks parameters");
      row = G.nodes[row].b;
    }
    V ctor_ty = value(row, rest(I), (u64)na << 32 | mk_sub(ctor->lps, ctor->nlp, list));
    result = true;
    while (is_pi(ctor_ty)) {
      V hd = dom(ctor_ty);
      if (!is_prop(hd) && !is_unit_like(hd)) {
        result = false;
        break;
      }
      V x = open_local(hd);
      ctor_ty = whnf(inst(ctor_ty, x));
    }
  } while (false);
  close_locals(open0);
  return result;
}

bool FK::def_eq_unit_like(V t, V s) {
  V t_type = whnf(type_of(t));
  if (format < 32) {
    // Lean 4.37: a structure whose one constructor has no fields
    V I = head(t_type);
    if (tag(I) != V_CONST) return false;
    const Decl* I_info = get(at(I).a);
    if (!(I_info->kind == DK_INDUCT && (I_info->flags & IF_ETA))) return false;
    const u32* ctors = I_info->ext + 1 + I_info->ext[0];
    if (ctors[0] == 0) fast_fail("structure without a constructor");
    const Decl* ctor = get(ctors[1]);
    if (ctor->kind != DK_CTOR) fast_fail("constructor expected");
    if (ctor->n4 != 0) return false;
    return def_eq_core(t_type, type_of(s));
  }
  if (!is_unit_like(t_type)) return false;
  return def_eq_core(t_type, type_of(s));
}

// Have the two been seen to become the same?
bool FK::same_result(V t, V s) const {
  static_assert(V_CONST == 3 && V_APP == 4 && V_PROJ == 5);
  const Val& a = at(t);
  const Val& b = at(s);
  if ((a.w & 15u) - 3u > 2u || (b.w & 15u) - 3u > 2u) return false;
  return (a.whnf && a.whnf == b.whnf) || (a.unf && a.unf == b.unf);
}

bool FK::def_eq_core(V t, V s) {
  FK_CHECK_STACK();
  tick();
  if (spent()) return false;
  int r = quick(t, s);
  if (r != Q_UNDEF) return r == Q_TRUE;
  if (same_result(t, s)) return true;

  const bool same = same_call(t, s);
  if (same && tag(at(t).a) == V_CONST) {
    // A type former never reduces and is no proof: its arguments decide. So do
    // a constructor's if it does not make a proof.
    if (at(t).w & VF_FORMER) return def_eq_call(t, s);
    const Decl* d = decl_of(at(t).a);
    if (d && d->kind == DK_CTOR && (info(at(t).a) & CI_DATA)) return def_eq_call(t, s);
  }

  if ((is_const0(t, WK.Bool_true) || is_const0(t, WK.Bool_false)) && decide(s, at(t).a)) return true;
  if ((is_const0(s, WK.Bool_true) || is_const0(s, WK.Bool_false)) && decide(t, at(s).a)) return true;

  // Proofs by reflection: a closed t against Bool.true is evaluated outright.
  // A file may have its own Bool.true, a type at that; so the levels count.
  if ((!is_open(t) || eager_reduce) && is_const0(s, WK.Bool_true)) {
    if (is_const0(whnf(t), WK.Bool_true)) return true;
  }

  r = proof_irrel(t, s);
  if (r != Q_UNDEF) return r == Q_TRUE;

  // Lean reduces first. Equal arguments settle it before anything is reduced,
  // and what reduces may be a loop of a million rounds.
  Unsettled pair;
  if (same) {
    r = probe_call(t, s);
    if (r == 1) return true;
    if (r < 0) pair = {t, s};
  } else if (tag(t) == V_PROJ && at(t).w == at(s).w && at(t).a == at(s).a && same_call(at(t).b, at(s).b)) {
    if (probe_call(at(t).b, at(s).b) == 1) return true;
  }
  if (spent()) return false;

  // No delta here, and projections reduce only by whnf_core.
  V t_n = whnf_core(t, true);
  V s_n = whnf_core(s, true);

  if (t_n != t || s_n != s) {
    r = quick(t_n, s_n);
    if (r != Q_UNDEF) return r == Q_TRUE;
  }

  r = lazy_delta(t_n, s_n, pair);
  if (r != Q_UNDEF) return r == Q_TRUE;

  if (tag(t_n) == V_CONST && is_const(s_n, at(t_n).a) && def_eq_levels(at(t_n).b, at(s_n).b)) return true;

  if (t_n == s_n) return true;   // the same local

  if (tag(t_n) == V_PROJ && at(t_n).w == at(s_n).w && at(t_n).a == at(s_n).a) {
    if (lazy_delta_proj(at(t_n).b, at(s_n).b, at(t_n).a, field(t_n))) return true;
  }

  // Again, now with whnf under projections.
  V t_nn = whnf_core(t_n);
  V s_nn = whnf_core(s_n);
  if (t_nn != t_n || s_nn != s_n) return def_eq_core(t_nn, s_nn);

  if (def_eq_app(t_n, s_n)) return true;
  if (spent()) return false;
  if (try_eta(t_n, s_n) || try_eta(s_n, t_n)) return true;
  if (try_eta_struct(t_n, s_n) || try_eta_struct(s_n, t_n)) return true;
  if (format < 32 && P.str_expand) {
    r = try_string_lit(t_n, s_n);
    if (r == Q_UNDEF) r = try_string_lit(s_n, t_n);
    if (r != Q_UNDEF) return r == Q_TRUE;
  }
  if (def_eq_unit_like(t_n, s_n)) return true;
  return false;
}

// ---------------------------------------------------------------------------
// One declaration.

bool FK::check_decl(const Decl* d) {
  st.decls++;
#ifdef PLU_COUNT
  st.why.now = FOR_OTHER;
  st.why.in_proof = 0;
#endif
  if (tier[0].used() > closed_limit || LP.n > (1u << 22) || subs.n > (1u << 20)) reset_session();
  else if (tier[1].used() > open_limit) reset_open();
  if (d->task >= tasks_seen) tasks_seen = d->task + 1;
  if (UNLIKELY(rd_count > RD_MOST)) forget_reads();
  rd_depth = 0;
  steps = 0;
  step_stop = ~0ull;
  step_hard = steps_in_all();
  probing = false;
  probe.begin(0);
  eq_no.clear();
  eq_out.clear();
  open_ty.clear();
  lcount.clear();
  stk.clear();
  far_stk.clear();
  fsp = fend;
  eager_reduce = false;
  shown = 0;
  run_out = nullptr;
  why = attempt(g_escape, [&] {
    if (d->nlp > canon.n) fast_fail("many universe parameters");
    for (u32 i = 0; i < d->nlp; i++)
      for (u32 j = i + 1; j < d->nlp; j++)
        if (d->lps[i] == d->lps[j]) fast_fail("duplicate universe level parameter");
    need_closed(d->type);
    u64 cx = mk_sub(d->lps, d->nlp, mk_levels(canon.d, d->nlp));
    COUNTING(last_lps = d->lps;)
    if (d->kind == DK_AXIOM || d->kind > DK_OPAQUE) {
      ensure_sort(typed<true>(d->type, fsp, cx));
      return;
    }
    need_closed(d->value);
    // Both sides start in the same frame with the same universe substitution.
    // Extend it once while the domains are identical rows. Even an unused
    // domain must be a type. Leave other domains to check_fun.
    u32 v = d->value, t = d->type;
    while (row_tag(v) == T_LAM && row_tag(t) == T_PI) {
      const Row& b = G.nodes[v];
      const Row& e = G.nodes[t];
      if (b.a != e.a) break;
      V x = PH;
      if (reads0(b.b) || reads0(e.b)) x = open_local(check_type(e.a, fsp, cx));
      else ensure_sort(typed<true>(e.a, fsp, cx));
      need_cells(1);
      fsp = vec::put_front(fsp, x);
      cx += CELL;
      v = b.b;
      t = e.b;
    }
    // imax u v normalizes to zero exactly when v does, so the residual
    // sort suffices for the theorem check. Keep the value for the body.
    V sort;
    const V expected = check_type(t, fsp, cx, &sort);
    if (d->kind == DK_THM && !L.normalizes_to_zero(at(sort).a)) fast_fail("theorem type is not a proposition");
    check_row(v, fsp, cx, expected);
  });
  st.steps += steps;
  st.rows += G.tasks[d->task].rows_end - (d->task ? G.tasks[d->task - 1].rows_end : 0);
  tell_steps(steps);
  if (!why) {
    st.accepted++;
    return true;
  }
  st.fallbacks++;
  // The reference kernel is next: do not hold much memory while it works.
  if ((u64)tier[0].used() + tier[1].used() > 4 * (u64)closed_limit) reset_session();
  return false;
}

static bool well_known(u32 name) {
  static const u32 known[] = {
#define X(id, s) WK.id,
      WK_NAMES(X)
#undef X
  };
  for (u32 k : known)
    if (k == name) return true;
  return false;
}

// A type of the block sees nothing of it, a constructor sees the types, and a
// recursor sees types and constructors: `find` does not find the others. Nor
// may an older value know of them. In a file whose order is good nothing that
// comes before the block names it. So a session that has seen no later record
// has not met the block, unless the kernel makes such constants itself: those
// blocks are for the reference kernel.
//
// While its constructors are checked, Lean takes a type for an axiom. Here too
// nothing can be made of its being inductive: that takes a constructor or the
// recursor.
u32 FK::check_block(u32 task, bool early) {
  const Task& T = G.tasks[task];
  const u32 n[3] = {T.ntypes, T.nctors, T.nrecs};
  u32 at = T.first, left = n[0] + n[1] + n[2], done = 0;
  for (u32 i = 0; i < left; i++)
    if (G.decls[at + i].safety != SAFE || well_known(G.decls[at + i].name)) return 0;
  if (task < tasks_seen) reset_session();
  const u64 decls = st.decls, accepted = st.accepted;   // both count whole records
  bool ok = true;
  u64 spent = 0;
  while (ok && done < 3) {
    hidden_at = at;
    hidden_n = early ? NONE - at : left;
    for (u32 i = 0; i < n[done] && ok; i++) {
      ok = check_decl(&G.decls[at + i]);
      if (early && (spent += steps) > step_limit) ok = false;
    }
    at += n[done];
    left -= n[done];
    done += ok;
  }
  hidden_n = 0;
  st.decls = decls;
  st.accepted = accepted;
  if (!ok) reset_session();   // a value may say that one of the block is unknown
  return done;
}
