// The reference kernel's terms. See ref.h.
#include "ref.h"

thread_local char* g_stack_limit = nullptr;

void stack_exhausted() { decline("recursion too deep"); }

void set_stack_limit(size_t stack_size) {
  char* here = (char*)__builtin_frame_address(0);
  size_t reserve = 256 * 1024;
  if (stack_size <= 2 * reserve) { g_stack_limit = nullptr; return; }
  g_stack_limit = here - (stack_size - reserve);
}

// Lean keeps the loose bound variable range in 20 bits and panics beyond it.
static const u32 MAX_LBR = (1u << 20) - 1;

void RStore::init() {
  names.arena = &arena;
  lv.init(&names);
  reset(false);
}

void RStore::reset(bool keep_names_apart) {
  arena.reset();
  names.reset();
  lv.reset();
  n.clear();
  first_app.clear();
  cons.clear();
  cons_cls.clear();
  lcons.clear();
  litcons.clear();
  names_matter = keep_names_apart;
  cls.clear();
  let_name.clear();
  lpool.clear();
  lpool.push(0);   // the empty list at offset 0
  lits.clear();
  fvars.clear();
  imp.clear();
}

// ---------------------------------------------------------------------------
// Hash-consing.

static FORCE_INLINE bool is_binder_tag(u32 t) { return t == T_LAM || t == T_PI; }

// The two children determine every other word of an application. Take the
// high bits of the sum so both children affect even a small table.
static FORCE_INLINE u64 app_hash(E f, E a) {
  return (f * 0x9E3779B97F4A7C15ull + a * 0xD1B54A32D192ED03ull) >> 32;
}

u64 RStore::node_hash(u32 w, u32 a, u32 b, u32 c, u32 d) const {
  u32 t = w & 15u;
  if (t == T_APP) return app_hash(a, b);
  if (!names_matter && is_binder_tag(t)) c = 0;
  return hash3(((u64)(w & (15u | F_X)) << 32) | a, ((u64)b << 32) | c, d);
}

// The children of a node, with each child replaced by its class and binder
// names dropped: equal for terms that Lean's `==` calls equal.
static FORCE_INLINE void erased_key(const Node& x, const u32* cls, u32 out[4]) {
  u32 t = x.w & 15u;
  out[0] = x.w & (15u | F_X);
  switch (t) {
    case T_APP: out[1] = cls[x.a]; out[2] = cls[x.b]; out[3] = 0; break;
    case T_LAM: case T_PI: out[1] = cls[x.a]; out[2] = cls[x.b]; out[3] = 0; break;
    case T_LET: out[1] = cls[x.a]; out[2] = cls[x.b]; out[3] = cls[x.c]; break;
    case T_PROJ: out[1] = x.a; out[2] = x.b; out[3] = cls[x.c]; break;
    case T_MDATA: out[1] = cls[x.a]; out[2] = 0; out[3] = 0; break;
    default: out[1] = x.a; out[2] = x.b; out[3] = x.c; break;
  }
}

u64 RStore::cls_hash(u32 id) const {
  u32 k[4];
  erased_key(n[id], cls.d, k);
  return hash3(((u64)k[0] << 32) | k[1], k[2], k[3]);
}

FORCE_INLINE E RStore::add_node(u32 where, Node x, u32 let) {
  if (n.n >= 0x0FFFFFF0u) decline("term store too large");
  const E id = n.n;
  if (UNLIKELY(id == MANY) && when_long) when_long();
  n.push(x);
  first_app.push(0);
  if (names_matter) {
    let_name.push(node_tag(x.w) == T_LET ? let : 0);
    cls.push(id);
    set_class(id);
  }
  if (where != NONE) cons.add(where, id, [&](u32 o) {
    const Node& y = n[o];
    return node_hash(y.w, y.a, y.b, y.c, names_matter ? let_name[o] : 0);
  });
  return id;
}

E RStore::intern(u32 w, u32 a, u32 b, u32 c, u32 d) {
  u32 t = w & 15u;
  u64 h = node_hash(w, a, b, c, d);
  u32 where;
  bool nm = names_matter;
  E r = cons.find(h, [&](u32 id) {
    const Node& x = n[id];
    if (((x.w ^ w) & (15u | F_X)) || x.a != a || x.b != b) return false;
    if (is_binder_tag(t)) {
      if (nm && x.c != c) return false;
    } else if (x.c != c) {
      return false;
    }
    if (nm && t == T_LET && let_name[id] != d) return false;
    return true;
  }, &where);
  if (r != NONE) return r;
  return add_node(where, Node{w, a, b, c}, d);
}

void RStore::set_class(E id) {
  u32 k[4];
  erased_key(n[id], cls.d, k);
  u64 ch = hash3(((u64)k[0] << 32) | k[1], k[2], k[3]);
  u32 cw;
  u32 rep = cons_cls.find(ch, [&](u32 o) {
    u32 ko[4];
    erased_key(n[o], cls.d, ko);
    return ko[0] == k[0] && ko[1] == k[1] && ko[2] == k[2] && ko[3] == k[3];
  }, &cw);
  if (rep != NONE) cls[id] = rep;
  else cons_cls.add(cw, id, [&](u32 o) { return cls_hash(o); });
}

E RStore::mk_bvar(u32 i) {
  if (i >= MAX_LBR) decline("bound variable index too large");
  return intern(T_BVAR | ((i + 1) << LBR_SHIFT), i, 0, 0, 0);
}

E RStore::mk_sort(Lv l) {
  return intern(T_SORT | (lv.has_param(l) ? F_LPARAM : 0), l, 0, 0, 0);
}

u32 RStore::intern_levels(const Lv* ls, u32 k) {
  if (k == 0) return 0;
  u64 h = hash_bytes((const u8*)ls, (size_t)k * 4, k);
  u32 where;
  u32 r = lcons.find(h, [&](u32 off) {
    return lpool[off] == k && memcmp(lpool.d + off + 1, ls, (size_t)k * 4) == 0;
  }, &where);
  if (r != NONE) return r;
  u32 off = lpool.n;
  lpool.push(k);
  // ls may point into lpool itself
  lpool.reserve((size_t)lpool.n + k);
  for (u32 i = 0; i < k; i++) lpool.push(ls[i]);
  lcons.add(where, off, [&](u32 o) {
    return hash_bytes((const u8*)(lpool.d + o + 1), (size_t)lpool[o] * 4, lpool[o]);
  });
  return off;
}

E RStore::mk_const(u32 name, const Lv* ls, u32 nls) {
  u32 fl = 0;
  for (u32 i = 0; i < nls; i++) if (lv.has_param(ls[i])) fl = F_LPARAM;
  // Copy first: ls may point into lpool, which interning can move.
  Lv tmp[8];
  Vec<Lv> big;
  const Lv* src = ls;
  if (ls >= lpool.d && ls < lpool.d + lpool.cap) {
    if (nls <= 8) {
      for (u32 i = 0; i < nls; i++) tmp[i] = ls[i];
      src = tmp;
    } else {
      big.append(ls, nls);
      src = big.d;
    }
  }
  u32 list = intern_levels(src, nls);
  return intern(T_CONST | fl, name, list, 0, 0);
}

E RStore::mk_app(E f, E a) {
  // Most new applications use a child just made. Keep the first pair
  // for each newer child out of the hash table. It is never displaced,
  // so an empty slot proves the pair is new. Zero is never an application
  // id since both children must already exist.
  u32 where = NONE;
  const E newer = f > a ? f : a;
  const E first = first_app[newer];
  if (!first) first_app[newer] = n.n;
  else {
    const Node& p = n[first];
    if (p.a == f && p.b == a) return first;
    E r = cons.find(app_hash(f, a), [&](u32 id) {
      const Node& x = n[id];
      return node_tag(x.w) == T_APP && x.a == f && x.b == a;
    }, &where);
    if (r != NONE) return r;
  }
  u32 wf = n[f].w, wa = n[a].w;
  u32 lf = wf >> LBR_SHIFT, la = wa >> LBR_SHIFT;
  u32 w = T_APP | ((wf | wa) & (F_LPARAM | F_FVAR)) | ((lf > la ? lf : la) << LBR_SHIFT);
  return add_node(where, Node{w, f, a, 0}, 0);
}

E RStore::mk_app_n(E f, const E* args, u32 k) {
  for (u32 i = 0; i < k; i++) f = mk_app(f, args[i]);
  return f;
}

E RStore::mk_rev_app(E f, const E* rev_args, u32 k) {
  while (k > 0) f = mk_app(f, rev_args[--k]);
  return f;
}

E RStore::mk_binder(u32 t, u32 name_info, E dom, E body) {
  u32 wd = n[dom].w, wb = n[body].w;
  u32 ld = wd >> LBR_SHIFT, lb = wb >> LBR_SHIFT;
  if (lb) lb--;
  u32 w = t | ((wd | wb) & (F_LPARAM | F_FVAR)) | ((ld > lb ? ld : lb) << LBR_SHIFT);
  return intern(w, dom, body, name_info, 0);
}

E RStore::mk_let(u32 name, E type, E val, E body, bool nondep) {
  u32 wt = n[type].w, wv = n[val].w, wb = n[body].w;
  u32 l = wt >> LBR_SHIFT, l2 = wv >> LBR_SHIFT, l3 = wb >> LBR_SHIFT;
  if (l3) l3--;
  if (l2 > l) l = l2;
  if (l3 > l) l = l3;
  u32 w = T_LET | (nondep ? F_X : 0) | ((wt | wv | wb) & (F_LPARAM | F_FVAR)) | (l << LBR_SHIFT);
  return intern(w, type, val, body, name);
}

E RStore::mk_proj(u32 sname, u32 idx, E e) {
  u32 we = n[e].w;
  return intern(T_PROJ | (we & (F_LPARAM | F_FVAR)) | (we & ~0xFFu), sname, idx, e, 0);
}

E RStore::mk_mdata(E e) {
  u32 we = n[e].w;
  return intern(T_MDATA | (we & (F_LPARAM | F_FVAR)) | (we & ~0xFFu), e, 0, 0, 0);
}

E RStore::mk_fvar(u32 id) { return intern(T_FVAR | F_FVAR, id, 0, 0, 0); }

E RStore::new_local(u32 name_info, E type, E value) {
  if (fvars.n >= 0x7FFFFFF0u) decline("too many local variables");
  FVarDecl d;
  d.type = type;
  d.value = value;
  d.name_info = name_info;
  fvars.push(d);
  return mk_fvar(fvars.n - 1);
}

u32 RStore::intern_lit(u32 kind, const void* p) {
  u64 h;
  if (kind == T_NAT) {
    h = bn_hash((const BN*)p) ^ 0x9e37;
  } else {
    const Str* s = (const Str*)p;
    h = hash_bytes(s->s, s->len, kind);
  }
  u32 where;
  u32 r = litcons.find(h, [&](u32 i) {
    const Lit& l = lits[i];
    if (l.kind != kind || l.h != h) return false;
    if (kind == T_NAT) return bn_eq((const BN*)l.p, (const BN*)p);
    const Str* x = (const Str*)l.p;
    const Str* y = (const Str*)p;
    return x->len == y->len && memcmp(x->s, y->s, x->len) == 0;
  }, &where);
  if (r != NONE) return r;
  Lit l;
  l.kind = kind;
  l.pad = 0;
  l.p = p;
  l.h = h;
  lits.push(l);
  litcons.add(where, lits.n - 1, [&](u32 i) { return lits[i].h; });
  return lits.n - 1;
}

E RStore::mk_nat_u64(u64 v) { return intern(T_NAT, (u32)v, (u32)(v >> 32), 0, 0); }

E RStore::mk_nat(const BN* b) {
  if (bn_fits_u64(b)) return mk_nat_u64(bn_low(b));
  return intern(T_NAT | F_X, intern_lit(T_NAT, b), 0, 0, 0);
}

E RStore::mk_str(const Str* s) { return intern(T_STR, intern_lit(T_STR, s), 0, 0, 0); }
E RStore::mk_bytes(const Str* s) { return intern(T_BYTES, intern_lit(T_BYTES, s), 0, 0, 0); }

const BN* RStore::nat_value(E e, Arena& a) const {
  if (nat_is_small(e)) return bn_from_u64(a, nat_small(e));
  return nat_big(e);
}

E RStore::get_app_args(E e, Vec<E>& args) const {
  u32 base = args.n;
  while (tag(e) == T_APP) {
    args.push(n[e].b);
    e = n[e].a;
  }
  for (u32 i = base, j = args.n; i + 1 < j; i++) {
    --j;
    E t = args[i];
    args[i] = args[j];
    args[j] = t;
  }
  return e;
}

E RStore::get_app_rev_args(E e, Vec<E>& args) const {
  while (tag(e) == T_APP) {
    args.push(n[e].b);
    e = n[e].a;
  }
  return e;
}

// ---------------------------------------------------------------------------
// Substitution.

E RStore::rebuild(E e, const Node& x, u32 a, u32 b, u32 c) {
  switch (x.w & 15u) {
    case T_APP: return (a == x.a && b == x.b) ? e : mk_app(a, b);
    case T_LAM: case T_PI: return (a == x.a && b == x.b) ? e : mk_binder(x.w & 15u, x.c, a, b);
    case T_LET:
      if (a == x.a && b == x.b && c == x.c) return e;
      return mk_let(names_matter ? let_name[e] : 0, a, b, c, x.w & F_X);
    case T_PROJ: return c == x.c ? e : mk_proj(x.a, x.b, c);
    case T_MDATA: return a == x.a ? e : mk_mdata(a);
    default: return e;
  }
}

#define MEMO_KEY(e, off) (((u64)(off) << 32) | (u64)(e))

// Answer at a closed child or a bound variable before opening another
// recursive frame. The depth still matters when the replacement is open.
FORCE_INLINE E RStore::inst_rec(E e, u32 offset) {
  u32 s1 = sub_start + offset;
  if (s1 >= lbr(e)) return e;
  CHECK_STACK();
  Node x = n[e];
  u32 t = x.w & 15u;
  if (t == T_BVAR) {
    u32 vidx = x.a;
    if (vidx < s1) return e;
    if (vidx - s1 < sub_n) {
      E r = sub[sub_rev ? sub_n - (vidx - s1) - 1 : vidx - s1];
      return !offset || !lbr(r) ? r : lift_loose_bvars(r, 0, offset);
    }
    return mk_bvar(vidx - sub_n);
  }
  return inst_open(e, offset);
}

NOINLINE E RStore::inst_open(E e, u32 offset) {
  Node x = n[e];
  u32 t = x.w & 15u;
  if (u32* m = memo_inst.find(MEMO_KEY(e, offset))) return *m;
  E r;
  switch (t) {
    case T_APP: {
      E a = inst_rec(x.a, offset);
      E b = inst_rec(x.b, offset);
      r = a == x.a && b == x.b ? e : mk_app(a, b);
      break;
    }
    case T_LAM: case T_PI: {
      E a = inst_rec(x.a, offset);
      E b = inst_rec(x.b, offset + 1);
      r = a == x.a && b == x.b ? e : mk_binder(t, x.c, a, b);
      break;
    }
    case T_LET: {
      E a = inst_rec(x.a, offset);
      E b = inst_rec(x.b, offset);
      E c = inst_rec(x.c, offset + 1);
      r = rebuild(e, x, a, b, c);
      break;
    }
    case T_PROJ: r = rebuild(e, x, x.a, x.b, inst_rec(x.c, offset)); break;
    case T_MDATA: r = rebuild(e, x, inst_rec(x.a, offset), 0, 0); break;
    default: r = e; break;
  }
  memo_inst.put(MEMO_KEY(e, offset), r);
  return r;
}

E RStore::instantiate_core(E e, u32 start, const E* subst, u32 k, bool rev) {
  if (k == 0 || start >= lbr(e)) return e;
  // An application of closed terms and bound variables at depth zero
  // needs no lifting or index shifts if all its variables are replaced.
  if (!start && lbr(e) <= k && is_app(e)) {
    E f = app_fn(e), a = app_arg(e);
    auto arg = [&](E x) {
      const u32 i = n[x].a;
      DCHECK(tag(x) == T_BVAR && i < k);
      return subst[rev ? k - i - 1 : i];
    };
    if (!lbr(a) || tag(a) == T_BVAR) {
      E val = lbr(a) ? arg(a) : a;
      if (!lbr(f)) return mk_app(f, val);
      if (tag(f) == T_BVAR) return mk_app(arg(f), val);
      if (is_app(f) && !lbr(app_fn(f)) && tag(app_arg(f)) == T_BVAR)
        return mk_app(mk_app(app_fn(f), arg(app_arg(f))), val);
    }
  }
  // A nested call would clobber the substitution in progress.
  const E* s_sub = sub;
  u32 s_n = sub_n, s_start = sub_start;
  bool s_rev = sub_rev;
  sub = subst;
  sub_n = k;
  sub_start = start;
  sub_rev = rev;
  memo_inst.clear();
  E r = inst_rec(e, 0);
  sub = s_sub;
  sub_n = s_n;
  sub_start = s_start;
  sub_rev = s_rev;
  return r;
}

E RStore::lift_rec(E e, u32 offset) {
  u32 s1 = shift_start + offset;
  if (s1 >= lbr(e)) return e;
  CHECK_STACK();
  Node x = n[e];
  u32 t = x.w & 15u;
  if (t == T_BVAR) return x.a >= s1 ? mk_bvar(x.a + shift_d) : e;
  if (u32* m = memo_lift.find(MEMO_KEY(e, offset))) return *m;
  E r;
  switch (t) {
    case T_APP: {
      E a = lift_rec(x.a, offset);
      E b = lift_rec(x.b, offset);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LAM: case T_PI: {
      E a = lift_rec(x.a, offset);
      E b = lift_rec(x.b, offset + 1);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LET: {
      E a = lift_rec(x.a, offset);
      E b = lift_rec(x.b, offset);
      E c = lift_rec(x.c, offset + 1);
      r = rebuild(e, x, a, b, c);
      break;
    }
    case T_PROJ: r = rebuild(e, x, x.a, x.b, lift_rec(x.c, offset)); break;
    case T_MDATA: r = rebuild(e, x, lift_rec(x.a, offset), 0, 0); break;
    default: r = e; break;
  }
  memo_lift.put(MEMO_KEY(e, offset), r);
  return r;
}

E RStore::lift_loose_bvars(E e, u32 start, u32 d) {
  if (d == 0 || start >= lbr(e)) return e;
  if ((u64)lbr(e) + d > MAX_LBR) decline("bound variable index too large");
  shift_start = start;
  shift_d = d;
  memo_lift.clear();
  return lift_rec(e, 0);
}

E RStore::lower_rec(E e, u32 offset) {
  u32 s1 = shift_start + offset;
  if (s1 >= lbr(e)) return e;
  CHECK_STACK();
  Node x = n[e];
  u32 t = x.w & 15u;
  if (t == T_BVAR) return x.a >= s1 ? mk_bvar(x.a - shift_d) : e;
  if (u32* m = memo_lower.find(MEMO_KEY(e, offset))) return *m;
  E r;
  switch (t) {
    case T_APP: {
      E a = lower_rec(x.a, offset);
      E b = lower_rec(x.b, offset);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LAM: case T_PI: {
      E a = lower_rec(x.a, offset);
      E b = lower_rec(x.b, offset + 1);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LET: {
      E a = lower_rec(x.a, offset);
      E b = lower_rec(x.b, offset);
      E c = lower_rec(x.c, offset + 1);
      r = rebuild(e, x, a, b, c);
      break;
    }
    case T_PROJ: r = rebuild(e, x, x.a, x.b, lower_rec(x.c, offset)); break;
    case T_MDATA: r = rebuild(e, x, lower_rec(x.a, offset), 0, 0); break;
    default: r = e; break;
  }
  memo_lower.put(MEMO_KEY(e, offset), r);
  return r;
}

E RStore::lower_loose_bvars(E e, u32 start, u32 d) {
  if (d == 0 || start >= lbr(e)) return e;
  shift_start = start;
  shift_d = d;
  memo_lower.clear();
  return lower_rec(e, 0);
}

bool RStore::has_rec(E e, u32 offset) {
  u32 ni = has_idx + offset;
  if (ni >= lbr(e)) return false;
  CHECK_STACK();
  const Node x = n[e];
  u32 t = x.w & 15u;
  if (t == T_BVAR) return x.a == ni;
  if (u32* m = memo_has.find(MEMO_KEY(e, offset))) return *m != 0;
  bool r;
  switch (t) {
    case T_APP: r = has_rec(x.a, offset) || has_rec(x.b, offset); break;
    case T_LAM: case T_PI: r = has_rec(x.a, offset) || has_rec(x.b, offset + 1); break;
    case T_LET: r = has_rec(x.a, offset) || has_rec(x.b, offset) || has_rec(x.c, offset + 1); break;
    case T_PROJ: r = has_rec(x.c, offset); break;
    case T_MDATA: r = has_rec(x.a, offset); break;
    default: r = false; break;
  }
  memo_has.put(MEMO_KEY(e, offset), r ? 1 : 0);
  return r;
}

bool RStore::has_loose_bvar(E e, u32 idx) {
  if (idx >= lbr(e)) return false;
  has_idx = idx;
  memo_has.clear();
  return has_rec(e, 0);
}

E RStore::abs_rec(E e, u32 offset) {
  if (!has_fvar(e)) return e;
  CHECK_STACK();
  Node x = n[e];
  u32 t = x.w & 15u;
  if (t == T_FVAR) {
    const FVarDecl& d = fvars[x.a];
    return d.run == abs_run && d.at < abs_n ? mk_bvar(offset + abs_n - d.at - 1) : e;
  }
  if (u32* m = memo_abs.find(MEMO_KEY(e, offset))) return *m;
  E r;
  switch (t) {
    case T_APP: {
      E a = abs_rec(x.a, offset);
      E b = abs_rec(x.b, offset);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LAM: case T_PI: {
      E a = abs_rec(x.a, offset);
      E b = abs_rec(x.b, offset + 1);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LET: {
      E a = abs_rec(x.a, offset);
      E b = abs_rec(x.b, offset);
      E c = abs_rec(x.c, offset + 1);
      r = rebuild(e, x, a, b, c);
      break;
    }
    case T_PROJ: r = rebuild(e, x, x.a, x.b, abs_rec(x.c, offset)); break;
    case T_MDATA: r = rebuild(e, x, abs_rec(x.a, offset), 0, 0); break;
    default: r = e; break;
  }
  memo_abs.put(MEMO_KEY(e, offset), r);
  return r;
}

// These become bound variables, as the binders of a term from the outside in.
void RStore::mark_bound(const E* fv, u32 k) {
  if (UNLIKELY(++abs_run == 0)) {
    for (FVarDecl& d : fvars) d.run = 0;
    abs_run = 1;
  }
  for (u32 i = 0; i < k; i++) {
    DCHECK(tag(fv[i]) == T_FVAR);
    FVarDecl& d = fvars[n[fv[i]].a];
    d.run = abs_run;
    d.at = i;
  }
}

// e under the first k of them.
E RStore::under_binders(E e, u32 k) {
  if (!has_fvar(e) || k == 0) return e;
  abs_n = k;
  memo_abs.clear();
  return abs_rec(e, 0);
}

E RStore::abstract(E e, const E* fv, u32 k) {
  if (!has_fvar(e) || k == 0) return e;
  mark_bound(fv, k);
  return under_binders(e, k);
}

E RStore::mk_binding(bool is_lambda, const E* fv, u32 k, E body, bool remove_dead_let) {
  mark_bound(fv, k);
  E r = under_binders(body, k);
  u32 i = k;
  while (i > 0) {
    --i;
    FVarDecl d = local(fv[i]);
    if (d.value != NONE) {
      if (!remove_dead_let || has_loose_bvar(r, 0)) {
        E type = under_binders(d.type, i);
        E value = under_binders(d.value, i);
        r = mk_let(d.name_info & 0x3FFFFFFFu, type, value, r, false);
      } else {
        r = lower_loose_bvars(r, 1, 1);
      }
    } else {
      E type = under_binders(d.type, i);
      r = mk_binder(is_lambda ? T_LAM : T_PI, d.name_info, type, r);
    }
  }
  return r;
}

void RStore::share_binders(Binders& b) {
  mark_bound(b.fv.d, b.fv.n);
  b.types.clear();
  for (u32 i = 0; i < b.fv.n; i++) {
    const FVarDecl d = local(b.fv[i]);
    DCHECK(d.value == NONE);
    b.types.push(under_binders(d.type, i));
  }
}

E RStore::mk_binding(bool is_lambda, Binders& b, const E* fv, u32 k, E body) {
  const u32 m = b.types.n, tag = is_lambda ? T_LAM : T_PI;
  b.fv.append(fv, k);
  mark_bound(b.fv.d, m + k);
  E r = under_binders(body, m + k);
  for (u32 i = m + k; i-- > 0;) {
    const FVarDecl d = local(b.fv[i]);
    DCHECK(d.value == NONE);
    r = mk_binder(tag, d.name_info, i < m ? b.types[i] : under_binders(d.type, i), r);
  }
#ifdef PLU_DEBUG
  if (r != mk_binding(is_lambda, b.fv.d, m + k, body)) decline("shared binders gave another term");
#endif
  b.fv.n = m;
  return r;
}

E RStore::lp_rec(E e) {
  if (!has_lparam(e)) return e;
  CHECK_STACK();
  Node x = n[e];
  u32 t = x.w & 15u;
  if (t == T_SORT) {
    Lv l = lv.subst(x.a);
    return l == x.a ? e : mk_sort(l);
  }
  if (u32* m = memo_lp.find(e)) return *m;
  E r;
  switch (t) {
    case T_CONST: {
      u32 off = x.b;
      u32 k = lpool[off];
      Lv tmp[8];
      Vec<Lv> big;
      Lv* out = tmp;
      if (k > 8) {
        big.resize(k);
        out = big.d;
      }
      bool changed = false;
      for (u32 i = 0; i < k; i++) {
        Lv o = lpool[off + 1 + i];
        out[i] = lv.subst(o);
        if (out[i] != o) changed = true;
      }
      r = changed ? mk_const(x.a, out, k) : e;
      break;
    }
    case T_APP: {
      E a = lp_rec(x.a);
      E b = lp_rec(x.b);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LAM: case T_PI: {
      E a = lp_rec(x.a);
      E b = lp_rec(x.b);
      r = rebuild(e, x, a, b, 0);
      break;
    }
    case T_LET: {
      E a = lp_rec(x.a);
      E b = lp_rec(x.b);
      E c = lp_rec(x.c);
      r = rebuild(e, x, a, b, c);
      break;
    }
    case T_PROJ: r = rebuild(e, x, x.a, x.b, lp_rec(x.c)); break;
    case T_MDATA: r = rebuild(e, x, lp_rec(x.a), 0, 0); break;
    default: r = e; break;
  }
  memo_lp.put(e, r);
  return r;
}

E RStore::instantiate_lparams(E e, const u32* ps, const Lv* ls, u32 k) {
  if (!has_lparam(e)) return e;
  lv.begin_subst(ps, ls, k);
  memo_lp.clear();
  return lp_rec(e);
}

E RStore::cheap_beta_reduce(E e) {
  if (!is_app(e)) return e;
  E fn = get_app_fn(e);
  if (tag(fn) != T_LAM) return e;
  Vec<E> args;
  get_app_args(e, args);
  u32 i = 0;
  while (tag(fn) == T_LAM && i < args.n) {
    i++;
    fn = bind_body(fn);
  }
  if (!has_loose_bvars(fn)) return mk_app_n(fn, args.d + i, args.n - i);
  if (tag(fn) == T_BVAR) return mk_app_n(args[i - n[fn].a - 1], args.d + i, args.n - i);
  return e;
}

// ---------------------------------------------------------------------------
// Terms of the export.


E RStore::import(u32 gid) {
  if (u32* m = imp.find(gid)) return *m;
  CHECK_STACK();
  const Node g = G.nodes[gid];
  E r;
  switch (node_tag(g.w)) {
    case T_BVAR: r = mk_bvar(g.a); break;
    case T_SORT: r = mk_sort(lv.import(g.a)); break;
    case T_CONST: {
      const u32* gl = const_levels(g);
      u32 k = gl[0];
      Lv tmp[8];
      Vec<Lv> big;
      Lv* out = tmp;
      if (k > 8) {
        big.resize(k);
        out = big.d;
      }
      for (u32 i = 0; i < k; i++) out[i] = lv.import(gl[1 + i]);
      r = mk_const(g.a, out, k);
      break;
    }
    case T_APP: {
      E a = import(g.a);
      E b = import(g.b);
      r = mk_app(a, b);
      break;
    }
    case T_LAM: case T_PI: {
      E a = import(g.a);
      E b = import(g.b);
      r = mk_binder(node_tag(g.w), g.c, a, b);
      break;
    }
    case T_LET: {
      E a = import(g.a);
      E b = import(g.b);
      E c = import(g.c);
      r = mk_let(names_matter ? export_let_name(gid) : 0, a, b, c, g.w & F_X);
      break;
    }
    case T_PROJ: r = mk_proj(g.a, g.b, import(g.c)); break;
    case T_NAT:
      if (g.w & F_X) r = mk_nat((const BN*)node_ptr(g));
      else r = mk_nat_u64(node_u64(g));
      break;
    case T_STR: r = mk_str((const Str*)node_ptr(g)); break;
    case T_BYTES: r = mk_bytes((const Str*)node_ptr(g)); break;
    case T_MDATA: r = mk_mdata(import(g.a)); break;
    default: bug(__FILE__, __LINE__, "unexpected node in the export");
  }
  imp.put(gid, r);
  return r;
}
