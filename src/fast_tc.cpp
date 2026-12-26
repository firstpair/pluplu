// The fast kernel's typing and conversion on values. The algorithm is Lean's
// (kernel/type_checker.cpp), rule for rule as the reference kernel has it;
// what differs is what a term is.
//
//  - The type of a function `fun x : A => b` is not built. It is the value
//    PILAM(A, b): asked for its codomain at x, it infers the type of b at x.
//    So no term is ever abstracted over a variable.
//  - `let x := v; b` is b with v in x's place, kept together with v and its
//    type so that they can be checked.
//  - A checked value is marked. The mark and every other fact kept about a
//    value depend on the value alone, so they last as long as the value.
#include "fast.h"
#include "ref.h"

static const u64 NAT_MAX_SIZE = 128ull * 1024 * 1024;   // LEAN_NAT_MAX_SIZE's default
static FORCE_INLINE u64 nat_size_in_bytes(const BN* b) { return (u64)(b->n ? b->n : 1) * 8; }
static const u32 MAX_FIELDS = 1u << 20;
// A reduction may go on this far beyond the budget of the guess it is part of
// (its result is kept, so the work is not lost), and one side of a comparison
// this far before the other gets its turn.
static const u64 WHNF_SLACK = 4096, WHNF_WAIT = 8192;

#define WKV(id) wk(WKI_##id, WK.id)

static FORCE_INLINE u64 pair_key(u32 a, u32 b) {
  return a < b ? ((u64)a << 32) | b : ((u64)b << 32) | a;
}

// ---------------------------------------------------------------------------
// Inference.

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
  V s = ensure_sort(infer(type, false));
  return L.normalizes_to_zero(N[s].a);
}

V FK::open_local(V dom) {
  bool found;
  u32* c = lcount.slot(dom, &found);
  if (!found) *c = 0;
  u32 k = (*c)++;
  open_ty.push(dom);
  return mk_local(k, dom);
}

void FK::close_local() {
  V dom = open_ty.pop();
  u32* c = lcount.find(dom);
  (*c)--;
}

V FK::const_type(V c) {
  const Decl* d = decl_of(c);
  if (!d) fast_fail("unknown constant");
  u32 list = N[c].b;
  if (d->nlp != LP[list]) fast_fail("incorrect number of universe levels");
  u32 sub = mk_sub(d->lps, d->nlp, list);
  return eval(d->type, subs[sub].root);
}

// A literal has a type only in a prelude that gives it one (prelude.h).
V FK::infer_lit(V v) {
  u32 t = tag(v);
  if (t == V_NAT) {
    if (!P.nat_ok) fast_fail("number literal, but Nat is not Lean's Nat");
    get(WK.Nat);
    if (!nat_small(v) && nat_size_in_bytes(bigs[N[v].a]) > NAT_MAX_SIZE) fast_fail("numeral too large");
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

V FK::infer_app(V v, bool checked) {
  V h = N[v].a;
  u32 n = N[v].c;
  V T = infer(h, checked);
  u32 i = 0;
  while (i < n) {
    if (!is_pi(T)) T = ensure_pi(T);
    if (checked) {
      // Open consecutive Pi binders directly in the export. Every argument
      // still gets checked against its domain at the preceding arguments.
      V dom = N[T].a;
      u32 row = N[T].b;
      Env env = N[T].c;
      for (;;) {
        V a = arg(v, i);
        V at = infer(a, true);
        if (at != dom) {
          bool ok;
          if (tag(a) == V_APP && N[a].c == 2 && is_const(N[a].a, WK.eagerReduce)) {
            bool saved = eager_reduce;
            eager_reduce = true;
            ok = def_eq(at, dom);
            eager_reduce = saved;
          } else {
            ok = def_eq(at, dom);
          }
          if (!ok) fast_fail("application type mismatch");
        }
        i++;
        if (tag(T) == V_PILAM) {
          T = inst(T, a);
          break;
        }
        env = push(env, reads0(row) ? a : PH);
        const Node& x = G.nodes[row];
        if (i == n || node_tag(x.w) != T_PI) {
          T = eval(row, env);
          break;
        }
        dom = eval(x.a, env);
        row = x.b;
      }
    } else {
      // Through the binders as the file wrote them: only the type that is
      // left after the last argument is made a value.
      bool lam = tag(T) == V_PILAM;
      u32 want = lam ? (u32)T_LAM : (u32)T_PI;
      u32 row = N[T].b;
      Env env = N[T].c;
      for (;;) {
        env = push(env, reads0(row) ? arg(v, i) : PH);
        i++;
        if (i == n) break;
        const Node& x = G.nodes[row];
        if ((x.w & 15u) != want) break;
        row = x.b;
      }
      V r = eval(row, env);
      T = lam ? infer(r, false) : r;
    }
  }
  return T;
}

V FK::infer_proj(V v, bool checked) {
  u32 sname = N[v].a;
  u32 idx = N[v].b;
  V s = N[v].c;
  V type = whnf(infer(s, checked));
  if (idx == 0xFFFFFFFFu) fast_fail("invalid projection");
  V I = head(type);
  u32 na = nargs(type);
  if (tag(I) != V_CONST) fast_fail("invalid projection");
  u32 I_name = N[I].a;
  if (I_name != sname) fast_fail("invalid projection");
  const Decl* I_info = get(I_name);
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
  const Decl* c_info = get(ctors[1]);
  u32 list = N[I].b;
  if (c_info->nlp != LP[list]) fast_fail("universe level count mismatch");
  u32 sub = mk_sub(c_info->lps, c_info->nlp, list);
  V r = eval(c_info->type, subs[sub].root);
  for (u32 i = 0; i < I_info->n1; i++) {
    r = whnf(r);
    if (tag(r) != V_PI) fast_fail("invalid projection");
    r = inst(r, arg(type, i));
  }
  bool is_prop_type = false;
  if (format < 32) is_prop_type = is_prop(type);
  for (u32 i = 0; i < idx; i++) {
    r = whnf(r);
    if (tag(r) != V_PI) fast_fail("invalid projection");
    if (pi_reads(r)) {
      if (is_prop_type && !is_prop(N[r].a)) fast_fail("invalid projection");
      r = inst(r, mk_proj(I_name, i, s));
    } else {
      r = inst(r, PH);
    }
  }
  r = whnf(r);
  if (tag(r) != V_PI) fast_fail("invalid projection");
  r = N[r].a;
  if (is_prop_type && !is_prop(r)) fast_fail("invalid projection");
  return r;
}

V FK::infer_miss(V v, bool checked) {
  CHECK_STACK();
  tick();
  const VNode n = N[v];
  V r;
  switch (n.w & 15u) {
    case V_SORT: r = mk_sort(L.succ(n.a)); break;
    case V_CONST: r = const_type(v); break;
    case V_LOCAL: r = n.b; break;
    case V_NAT: case V_STR: case V_BYTES: r = infer_lit(v); break;
    case V_APP: r = infer_app(v, checked); break;
    case V_PROJ: r = infer_proj(v, checked); break;
    case V_LAM: {
      V body_ty = 0;
      if (checked) {
        ensure_sort(infer(n.a, true));
        if (reads0(n.b)) {
          V x = open_local(n.a);
          body_ty = infer(inst(v, x), true);
          close_local();
        } else {
          body_ty = infer(inst(v, PH), true);
        }
      }
      r = intern(V_PILAM | (n.w & VF_OPEN), n.a, n.b, n.c);
      // Substitution for the local leaves a closed type unchanged. The
      // body itself can still depend on the argument and was checked above.
      if (body_ty && !is_open(body_ty)) M[r].closed_codomain() = body_ty;
      break;
    }
    case V_PI: case V_PILAM: {
      bool chk = checked && (n.w & 15u) == V_PI;
      V s1 = ensure_sort(infer(n.a, chk));
      Lv l1 = N[s1].a;
      V s2;
      if (reads0(n.b)) {
        V x = open_local(n.a);
        s2 = ensure_sort(infer(inst(v, x), chk));
        close_local();
      } else {
        s2 = ensure_sort(infer(inst(v, PH), chk));
      }
      r = mk_sort(L.mk_imax(l1, N[s2].a));
      break;
    }
    case V_LET: {
      if (checked) {
        ensure_sort(infer(n.a, true));
        V vt = infer(n.b, true);
        if (vt != n.a && !def_eq(vt, n.a)) fast_fail("let value type mismatch");
      }
      r = infer(n.c, checked);
      break;
    }
    default: fast_fail("no type");
  }
  u32 old = M[v].ty;
  M[v].ty = r | (checked ? TY_CHECKED : (old & TY_CHECKED));
  return r;
}

// ---------------------------------------------------------------------------
// Definitional equality.

bool FK::def_eq(V a, V b) {
  if (a == b) return true;
  if (spent()) return false;
  bool r = def_eq_core(a, b);
  if (r) eq_yes.put(pair_key(a, b), 1);
  return r;
}

bool FK::def_eq_binding(V a, V b) {
  CHECK_STACK();
  V d1 = N[a].a, d2 = N[b].a;
  if (d1 != d2 && !def_eq(d1, d2)) return false;
  if (pi_reads(a) || pi_reads(b)) {
    V x = open_local(d2);
    V ba = inst(a, x);
    V bb = inst(b, x);
    bool r = def_eq(ba, bb);
    close_local();
    return r;
  }
  V ba = inst(a, PH);
  V bb = inst(b, PH);
  return def_eq(ba, bb);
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
  if (eq_yes.count && eq_yes.has(pair_key(a, b))) return Q_TRUE;
  u32 ta = tag(a), tb = tag(b);
  if (ta == V_PILAM) ta = V_PI;
  if (tb == V_PILAM) tb = V_PI;
  if (ta == tb) {
    switch (ta) {
      case V_LAM: case V_PI: return def_eq_binding(a, b) ? Q_TRUE : Q_FALSE;
      case V_SORT: return L.is_equiv(N[a].a, N[b].a) ? Q_TRUE : Q_FALSE;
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
  u32 n = N[a].c;
  if (n != N[b].c) return false;
  for (u32 i = n; i-- > 0;) {
    if (!def_eq(arg(a, i), arg(b, i))) return false;
  }
  return true;
}

bool FK::same_call(V a, V b) const {
  if (tag(a) != V_APP || tag(b) != V_APP || N[a].c != N[b].c) return false;
  const VNode& f = N[N[a].a];
  const VNode& g = N[N[b].a];
  u32 tf = f.w & 15u;
  if (N[a].a == N[b].a) return tf != V_LAM && tf != V_LET;
  if (tf != (g.w & 15u)) return false;
  if (tf == V_CONST) return f.a == g.a;
  // f.i a and g.i b: worth a look if f and g are the same call in turn.
  if (tf == V_PROJ) return f.a == g.a && f.b == g.b && same_call(f.c, g.c);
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
  return tag(f) == V_CONST ? def_eq_levels(N[f].b, N[g].b) : def_eq(f, g);
}

bool FK::def_eq_call(V a, V b) { return def_eq_heads(N[a].a, N[b].a) && def_eq_args(a, b); }

// Two products of the same factors by instances that were found on different
// ways: what costs is the instances, and they come back with every product.
// So the pair of arguments that used the budget up is remembered with what it
// had, and is not tried again on less.
bool FK::guess_args(V a, V b) {
  u32 n = N[a].c;
  for (u32 i = n; i-- > 0;) {
    V x = arg(a, i), y = arg(b, i);
    if (x == y) continue;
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

// Run the comparison f on a budget. Its answer is 1 or 0; -1 says that the
// budget did not suffice, now or at an earlier try for the same key. A guess
// within a guess runs on the budget of the outer one.
template <class F> int FK::guess(u64 key, F&& f) {
  if (probing) return f() ? 1 : 0;
  const u64 budget = probe.next(steps);
  if (eq_out.count) {
    if (u32* had = eq_out.find(key))
      if (*had >= budget) return -1;
  }
  st.probes++;
  const u64 from = steps, hard0 = step_hard;
  const u32 stk0 = stk.n, open0 = open_ty.n;
  const bool eager0 = eager_reduce;
  if (budget < step_limit - steps) step_stop = steps + budget;
  if (budget + WHNF_SLACK < step_hard - steps) step_hard = steps + budget + WHNF_SLACK;
  probing = true;
  cut = false;
  int r;
  try {
    r = f() ? 1 : cut || spent() ? -1 : 0;
  } catch (ProbeOut&) {
    // What was found out on the way stands: every fact is noted when it is
    // complete. Only the work in progress is dropped.
    r = -1;
    stk.n = stk0;
    while (open_ty.n > open0) close_local();
    eager_reduce = eager0;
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

int FK::probe_call(V a, V b) {
  u64 pk = pair_key(a, b);
  if (eq_no.count && eq_no.has(pk)) return 0;
  // Where nothing can reduce there is no other way, so nothing to save.
  int r = probing || !may_reduce(N[a].a)
              ? def_eq_call(a, b)
              : guess(pk, [&] { return def_eq_heads(N[a].a, N[b].a) && guess_args(a, b); });
  if (r == 0 && !spent()) eq_no.put(pk, 1);
  return r;
}

bool FK::def_eq_app(V a, V b) {
  if (tag(a) != V_APP || tag(b) != V_APP) return false;
  u32 n = N[a].c;
  if (n != N[b].c) return false;
  if (eq_no.count && eq_no.has(pair_key(a, b))) return false;
  if (!def_eq(N[a].a, N[b].a)) return false;
  for (u32 i = 0; i < n; i++) {
    if (!def_eq(arg(a, i), arg(b, i))) return false;
  }
  return true;
}

int FK::proof_irrel(V a, V b) {
  V ta = infer(a, false);
  if (!is_prop(ta)) return Q_UNDEF;
  V tb = infer(b, false);
  return def_eq(ta, tb) ? Q_TRUE : Q_FALSE;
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

// A step, unless it takes long: 1, or -1 when the budget did not suffice.
int FK::step_on_budget(V v, V* out) {
  V u;
  unfold(v, &u);
  switch (tag(u)) {
    case V_APP: case V_PROJ: case V_LET: break;
    default: *out = u; return 1;
  }
  if (V m = M[u].corec) {
    *out = m;
    return 1;
  }
  if (probing) {   // on that budget
    *out = whnf_core(u, true);
    return 1;
  }
  const u64 hard0 = step_hard;
  const u32 stk0 = stk.n, open0 = open_ty.n;
  const bool eager0 = eager_reduce;
  if (WHNF_WAIT < step_hard - steps) step_hard = steps + WHNF_WAIT;
  int r = 1;
  try {
    *out = whnf_core(u, true);
  } catch (ProbeOut&) {
    r = -1;
    stk.n = stk0;
    while (open_ty.n > open0) close_local();
    eager_reduce = eager0;
    st.waited++;
  }
  step_hard = hard0;
  return r;
}

FK::Status FK::lazy_delta_step(V& t_n, V& s_n) {
  const Decl* d_t = is_delta(t_n);
  const Decl* d_s = is_delta(s_n);
  if (!d_t && !d_s) return ST_UNKNOWN;
  V u = 0;
  if (d_t && !d_s) {
    // If s_n is a projection application, unfold that instead.
    V s_new;
    if (try_unfold_proj_app(s_n, &s_new)) {
      s_n = s_new;
    } else {
      unfold(t_n, &u);
      t_n = whnf_core(u, true);
    }
  } else if (!d_t && d_s) {
    V t_new;
    if (try_unfold_proj_app(t_n, &t_new)) {
      t_n = t_new;
    } else {
      unfold(s_n, &u);
      s_n = whnf_core(u, true);
    }
  } else {
    int c = compare_hints(d_t, d_s);
    if (c < 0) {
      unfold(t_n, &u);
      t_n = whnf_core(u, true);
    } else if (c > 0) {
      unfold(s_n, &u);
      s_n = whnf_core(u, true);
    } else {
      if (tag(t_n) == V_APP && tag(s_n) == V_APP && d_t == d_s && d_t->hint == HINT_REGULAR) {
        // Same head: equal arguments settle it without unfolding.
        if (same_call(t_n, s_n) && probe_call(t_n, s_n) == 1) return ST_EQUAL;
        if (spent()) return ST_DIFF;
      }
      // Both sides. What takes long waits: the other may meanwhile become
      // what this one is.
      const V t0 = t_n, s0 = s_n;
      V x;
      int done_t = step_on_budget(t_n, &x);
      if (done_t == 1) {
        t_n = x;
        if (t_n == s0) return ST_EQUAL;
      }
      int done_s = step_on_budget(s_n, &x);
      if (done_s == 1) {
        s_n = x;
        if (s_n == t0) return ST_EQUAL;
      }
      if (done_t != 1) t_n = step(t0);
      if (done_s != 1) s_n = step(s0);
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
      *pred = mk_nat_bn(bn_pred(arena, bigs[N[v].a]));
      if (bigs.n == before) arena.release_to(mark);
      return true;
    }
  }
  if (tag(v) == V_APP && N[v].c == 1 && is_const0(N[v].a, WK.Nat_succ)) {
    *pred = A[N[v].b];
    return true;
  }
  return false;
}

int FK::def_eq_offset(V t, V s) {
  if (!P.nat_ok) return Q_UNDEF;
  if (is_nat_zero(t) && is_nat_zero(s)) return Q_TRUE;
  V pred_t, pred_s;
  if (!is_nat_succ(t, &pred_t)) return Q_UNDEF;
  if (!is_nat_succ(s, &pred_s)) return Q_UNDEF;
  return def_eq_core(pred_t, pred_s) ? Q_TRUE : Q_FALSE;
}

int FK::lazy_delta(V& t_n, V& s_n) {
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
    switch (lazy_delta_step(t_n, s_n)) {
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
  for (;;) {
    tick();
    if (spent()) return false;
    switch (lazy_delta_step(t_n, s_n)) {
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
  V s_type = whnf(infer(s, false));
  u32 base = stk.n;
  u32 opened = 0;
  bool ok = true;
  for (u64 i = 0; i < n_exps; i++) {
    if (!is_pi(s_type)) {
      ok = false;
      break;
    }
    V x = open_local(N[s_type].a);
    opened++;
    stk.push(x);
    s_type = whnf(inst(s_type, x));
  }
  bool applied = false;
  if (ok) {
    V app = mk_app(s, stk.d + base, (u32)n_exps);
    V r;
    if (ind_reduce(app, false, &r)) {
      V tx = mk_app(t, stk.d + base, (u32)n_exps);
      *res = def_eq(tx, r) ? 1 : 0;
      applied = true;
    }
  }
  stk.n = base;
  for (u32 i = 0; i < opened; i++) close_local();
  return applied;
}

// (fun x : A => B) =?= s, by eta-expanding s
bool FK::try_eta(V t, V s) {
  if (tag(t) == V_LAM && tag(s) != V_LAM) {
    V s_type = whnf(infer(s, false));
    if (!is_pi(s_type)) return false;
    V d1 = N[t].a, d2 = N[s_type].a;
    if (d1 != d2 && !def_eq(d1, d2)) return false;
    V x = open_local(d2);
    V bt = inst(t, x);
    V bs = mk_app1(s, x);
    bool r = def_eq(bt, bs);
    close_local();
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
  V t_type = infer(t, false);
  V s_type = infer(s, false);
  if (!def_eq(t_type, s_type)) return false;
  u64 num_ctor_args = (u64)sf_info->n3 + sf_info->n4;
  u32 nparams = sf_info->n3;
  u32 opened = 0;
  if (nargs(s) < num_ctor_args) {
    // s is a constructor application, so its type is already a telescope.
    u32 base = stk.n;
    while (is_pi(s_type)) {
      V x = open_local(N[s_type].a);
      opened++;
      stk.push(x);
      s_type = inst(s_type, x);
    }
    if (stk.n > base) {
      t = mk_app(t, stk.d + base, stk.n - base);
      s = mk_app(s, stk.d + base, stk.n - base);
    }
    stk.n = base;
  }
  bool r = true;
  u32 ns = nargs(s);
  for (u32 i = nparams; i < ns; i++) {
    V proj = mk_proj(induct, i - nparams, t);
    if (!def_eq(proj, arg(s, i))) {
      r = false;
      break;
    }
  }
  for (u32 i = 0; i < opened; i++) close_local();
  return r;
}

// Lean 4.37: a string literal against `String.ofList l`
int FK::try_string_lit(V t, V s) {
  if (tag(t) == V_STR && tag(s) == V_APP && N[s].c == 1 && is_const0(N[s].a, WK.String_ofList))
    return def_eq_core(whnf(string_lit_to_ctor(t)), s) ? Q_TRUE : Q_FALSE;
  return Q_UNDEF;
}

bool FK::is_unit_like(V t) {
  if (u32* hit = unit_like.find(t)) return *hit != 0;
  bool r = is_unit_like_core(t);
  unit_like.put(t, r ? 1 : 0);
  return r;
}

// A type `A1 -> ... -> An -> I As` where I is a structure with eta whose
// fields are all propositions or unit-like in turn.
bool FK::is_unit_like_core(V t) {
  CHECK_STACK();
  u32 opened = 0;
  bool result = false;
  V I = whnf(t);
  while (is_pi(I)) {
    V x = open_local(N[I].a);
    opened++;
    I = whnf(inst(I, x));
  }
  do {
    V Ih = head(I);
    if (tag(Ih) != V_CONST) break;
    const Decl* I_info = get(N[Ih].a);
    if (!(I_info->kind == DK_INDUCT && (I_info->flags & IF_ETA))) break;
    const u32* ctors = I_info->ext + 1 + I_info->ext[0];
    if (ctors[0] == 0) fast_fail("structure without a constructor");
    const Decl* ctor = get(ctors[1]);
    if (ctor->kind != DK_CTOR) fast_fail("constructor expected");
    u32 list = N[Ih].b;
    if (LP[list] != ctor->nlp) fast_fail("universe level count mismatch");
    u32 sub = mk_sub(ctor->lps, ctor->nlp, list);
    // The constructor's type at the type's arguments: its first binders, as written.
    u32 na = nargs(I);
    u32 row = ctor->type;
    Env env = subs[sub].root;
    for (u32 i = 0; i < na; i++) {
      const Node& x = G.nodes[row];
      if ((x.w & 15u) != T_PI) fast_fail("constructor type lacks parameters");
      u32 body = x.b;
      env = push(env, reads0(body) ? arg(I, i) : PH);
      row = body;
    }
    V ctor_ty = eval(row, env);
    result = true;
    while (is_pi(ctor_ty)) {
      V hd = N[ctor_ty].a;
      if (!is_prop(hd) && !is_unit_like(hd)) {
        result = false;
        break;
      }
      V x = open_local(hd);
      opened++;
      ctor_ty = whnf(inst(ctor_ty, x));
    }
  } while (false);
  for (u32 i = 0; i < opened; i++) close_local();
  return result;
}

bool FK::def_eq_unit_like(V t, V s) {
  V t_type = whnf(infer(t, false));
  if (format < 32) {
    // Lean 4.37: a structure whose one constructor has no fields
    V I = head(t_type);
    if (tag(I) != V_CONST) return false;
    const Decl* I_info = get(N[I].a);
    if (!(I_info->kind == DK_INDUCT && (I_info->flags & IF_ETA))) return false;
    const u32* ctors = I_info->ext + 1 + I_info->ext[0];
    if (ctors[0] == 0) fast_fail("structure without a constructor");
    const Decl* ctor = get(ctors[1]);
    if (ctor->kind != DK_CTOR) fast_fail("constructor expected");
    if (ctor->n4 != 0) return false;
    return def_eq_core(t_type, infer(s, false));
  }
  if (!is_unit_like(t_type)) return false;
  return def_eq_core(t_type, infer(s, false));
}

bool FK::def_eq_core(V t, V s) {
  CHECK_STACK();
  tick();
  if (spent()) return false;
  int r = quick(t, s);
  if (r != Q_UNDEF) return r == Q_TRUE;

  const bool same = same_call(t, s);
  if (same && tag(N[t].a) == V_CONST) {
    // A type former never reduces and is no proof: its arguments decide.
    const Decl* d = decl_of(N[t].a);
    if (d && d->kind == DK_INDUCT) return def_eq_call(t, s);
  }

  // Proofs by reflection: a closed t against Bool.true is evaluated outright.
  if ((!is_open(t) || eager_reduce) && is_const(s, WK.Bool_true)) {
    if (is_const(whnf(t), WK.Bool_true)) return true;
  }

  r = proof_irrel(t, s);
  if (r != Q_UNDEF) return r == Q_TRUE;

  // Lean reduces first. Equal arguments settle it before anything is reduced,
  // and what reduces may be a loop of a million rounds.
  if (same) {
    if (probe_call(t, s) == 1) return true;
  } else if (tag(t) == V_PROJ && tag(s) == V_PROJ && N[t].a == N[s].a && N[t].b == N[s].b &&
             same_call(N[t].c, N[s].c)) {
    if (probe_call(N[t].c, N[s].c) == 1) return true;
  }
  if (spent()) return false;

  // No delta here, and projections reduce only by whnf_core.
  V t_n = whnf_core(t, true);
  V s_n = whnf_core(s, true);

  if (t_n != t || s_n != s) {
    r = quick(t_n, s_n);
    if (r != Q_UNDEF) return r == Q_TRUE;
  }

  r = lazy_delta(t_n, s_n);
  if (r != Q_UNDEF) return r == Q_TRUE;

  if (tag(t_n) == V_CONST && tag(s_n) == V_CONST && N[t_n].a == N[s_n].a && def_eq_levels(N[t_n].b, N[s_n].b))
    return true;

  if (t_n == s_n) return true;   // the same local

  if (tag(t_n) == V_PROJ && tag(s_n) == V_PROJ && N[t_n].a == N[s_n].a && N[t_n].b == N[s_n].b &&
      N[t_n].b != 0xFFFFFFFFu) {
    if (lazy_delta_proj(N[t_n].c, N[s_n].c, N[t_n].a, N[t_n].b)) return true;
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
  if (N.n > value_limit) reset_session();
  steps = 0;
  step_stop = ~0ull;
  step_hard = step_limit;
  probing = false;
  probe.begin(0);
  eq_no.clear();
  eq_out.clear();
  open_ty.clear();
  lcount.clear();
  stk.clear();
  eager_reduce = false;
  why = nullptr;
  try {
    if (d->nlp > canon.n) fast_fail("many universe parameters");
    for (u32 i = 0; i < d->nlp; i++)
      for (u32 j = i + 1; j < d->nlp; j++)
        if (d->lps[i] == d->lps[j]) fast_fail("duplicate universe level parameter");
    u32 list = mk_levels(canon.d, d->nlp);
    u32 sub = mk_sub(d->lps, d->nlp, list);
    Env root = subs[sub].root;
    V T = eval(d->type, root);
    ensure_sort(infer(T, true));
    if (d->kind == DK_THM && !is_prop(T)) fast_fail("theorem type is not a proposition");
    if (d->kind != DK_AXIOM) {
      V v = eval(d->value, root);
      V vt = infer(v, true);
      if (!def_eq(vt, T)) fast_fail("the value's type does not match the declared type");
    }
    st.steps += steps;
    st.accepted++;
    return true;
  } catch (Fallback& f) {
    why = f.why;
  } catch (Declined&) {
    why = "declined";
  } catch (KernelError& e) {
    why = e.msg;
  } catch (OutOfFuel&) {
    why = "out of fuel";
  }
  st.steps += steps;
  st.fallbacks++;
  // The reference kernel is next: do not hold much memory while it works.
  if (N.n > 4 * (u64)value_limit) reset_session();
  return false;
}
