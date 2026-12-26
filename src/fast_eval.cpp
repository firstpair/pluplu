// The fast kernel's store: interned values, environments, universe levels,
// and evaluation of the export's rows into values.
#include "fast.h"
#include "ref.h"

void fast_fail(const char* why) { throw Fallback{why}; }

void FK::out_of_steps() {
  if (steps > step_limit) fast_fail("step budget");
  throw ProbeOut{};
}

void FastStats::print() const {
  auto M = [](u64 x) { return (double)x * 1e-6; };
  fprintf(stderr,
          "  %llu sessions, %.2fM values, %.2fM environments, %.2fM evals + %.2fM cached, %.2fM steps\n",
          (unsigned long long)resets, M(values), M(envs), M(evals), M(eval_hits), M(steps));
  fprintf(stderr, "  %.2fM guesses at equal arguments, %.2fM ran out after %.2fM steps; %llu thrown, %llu steps put off\n",
          M(probes), M(probes_out), M(probe_lost), (unsigned long long)thrown, (unsigned long long)waited);
}

// ---------------------------------------------------------------------------
// Tables.

void HTab::init(u32 cap_pow2) {
  base_cap = cap_pow2;
  t = (Slot*)xmalloc((size_t)cap_pow2 * sizeof(Slot));
  memset((void*)t, 0, (size_t)cap_pow2 * sizeof(Slot));
  mask = cap_pow2 - 1;
  count = 0;
}

void HTab::clear() {
  if ((u64)mask + 1 > (u64)base_cap * 4) {
    free(t);
    init(base_cap);
    return;
  }
  memset((void*)t, 0, ((size_t)mask + 1) * sizeof(Slot));
  count = 0;
}

void HTab::grow() {
  u32 oc = mask + 1;
  if (oc >= (1u << 30)) fast_fail("table too large");
  Slot* old = t;
  u32 nc = oc * 2;
  t = (Slot*)xmalloc((size_t)nc * sizeof(Slot));
  memset((void*)t, 0, (size_t)nc * sizeof(Slot));
  mask = nc - 1;
  for (u32 i = 0; i < oc; i++) {
    if (!old[i].id) continue;
    u32 j = old[i].h & mask;
    while (t[j].id) j = (j + 1) & mask;
    t[j] = old[i];
  }
  free(old);
}

static FORCE_INLINE u64 hstep(u64 h, u64 x) {
  h = (h ^ x) * 0x9E3779B97F4A7C15ull;
  return h ^ (h >> 32);
}
static FORCE_INLINE u32 hfin(u64 h) {
  h *= 0xD6E8FEB86659FD93ull;
  return (u32)(h >> 32);
}
static FORCE_INLINE u32 h4(u32 w, u32 a, u32 b, u32 c) {
  return hfin(hstep(hstep(0x243F6A8885A308D3ull, ((u64)w << 32) | a), ((u64)b << 32) | c));
}

// ---------------------------------------------------------------------------
// Values.

static const u32 KEY_BITS = 15u | VF_BIG;
static const u32 LVC_SIZE = 1u << 14;

V FK::intern(u32 w, u32 a, u32 b, u32 c) {
  u32 h = h4(w & KEY_BITS, a, b, c);
  u32 i = h & vt.mask;
  for (;;) {
    HTab::Slot s = vt.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const VNode& n = N[s.id];
      if (n.a == a && n.b == b && n.c == c && ((n.w ^ w) & KEY_BITS) == 0) return s.id;
    }
    i = (i + 1) & vt.mask;
  }
  if (UNLIKELY(N.n >= value_cap)) fast_fail("too many values");
  V id = N.n;
  N.push(VNode{w, a, b, c});
  M.push(VMemo{0, 0, 0, 0, 0});
  vt.t[i] = HTab::Slot{h, id};
  vt.added();
  return id;
}

// A constant carries its declaration, looked up when the value is made.
V FK::mk_const(u32 name, u32 list) {
  u32 h = h4(V_CONST, name, list, 0);
  u32 i = h & vt.mask;
  for (;;) {
    HTab::Slot s = vt.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const VNode& n = N[s.id];
      if ((n.w & 15u) == V_CONST && n.a == name && n.b == list) return s.id;
    }
    i = (i + 1) & vt.mask;
  }
  if (UNLIKELY(N.n >= value_cap)) fast_fail("too many values");
  const Decl* d = find(name);
  V id = N.n;
  N.push(VNode{V_CONST, name, list, d ? (u32)(d - G.decls) + 1 : 0});
  M.push(VMemo{0, 0, 0, 0, 0});
  vt.t[i] = HTab::Slot{h, id};
  vt.added();
  return id;
}

V FK::mk_app(V hd, const V* as, u32 n) {
  if (n == 0) return hd;
  // An application never heads an application: the runs are joined.
  u32 hn = 0, hoff = 0;
  if (tag(hd) == V_APP) {
    hn = N[hd].c;
    hoff = N[hd].b;
    hd = N[hd].a;
  }
  u64 hh = hstep(0x13198A2E03707344ull, hd);
  for (u32 i = 0; i < hn; i++) hh = hstep(hh, A[hoff + i]);
  for (u32 i = 0; i < n; i++) hh = hstep(hh, as[i]);
  u32 h = hfin(hh);
  u32 total = hn + n;
  u32 i = h & vt.mask;
  for (;;) {
    HTab::Slot s = vt.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const VNode& x = N[s.id];
      if ((x.w & 15u) == V_APP && x.a == hd && x.c == total) {
        const u32* xs = A.d + x.b;
        bool same = true;
        for (u32 k = 0; k < hn; k++) {
          if (xs[k] != A[hoff + k]) { same = false; break; }
        }
        if (same) {
          for (u32 k = 0; k < n; k++) {
            if (xs[hn + k] != as[k]) { same = false; break; }
          }
          if (same) return s.id;
        }
      }
    }
    i = (i + 1) & vt.mask;
  }
  if (UNLIKELY(N.n >= value_cap)) fast_fail("too many values");
  // The arguments given may be in the pool, which may move as it grows.
  bool in_pool = as >= A.d && as < A.d + A.n;
  size_t aoff = in_pool ? (size_t)(as - A.d) : 0;
  if (UNLIKELY((u64)A.n + total > 0xFFFFFFF0ull)) fast_fail("too many arguments");
  A.reserve((size_t)A.n + total);
  if (in_pool) as = A.d + aoff;
  u32 start = A.n;
  u32 open = N[hd].w;
  for (u32 k = 0; k < hn; k++) {
    V x = A[hoff + k];
    A.d[start + k] = x;
    open |= N[x].w;
  }
  for (u32 k = 0; k < n; k++) {
    V x = as[k];
    A.d[start + hn + k] = x;
    open |= N[x].w;
  }
  A.n = start + total;
  V id = N.n;
  N.push(VNode{V_APP | (open & VF_OPEN), hd, start, total});
  M.push(VMemo{0, 0, 0, 0, 0});
  vt.t[i] = HTab::Slot{h, id};
  vt.added();
  return id;
}

V FK::mk_nat_bn(const BN* b) {
  if (bn_fits_u64(b)) return mk_nat(bn_low(b));
  u32 h = hfin(hstep(0xA4093822299F31D0ull, bn_hash(b)));
  u32 i = h & vt.mask;
  for (;;) {
    HTab::Slot s = vt.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const VNode& x = N[s.id];
      if ((x.w & KEY_BITS) == (V_NAT | VF_BIG) && bn_eq(bigs[x.a], b)) return s.id;
    }
    i = (i + 1) & vt.mask;
  }
  if (UNLIKELY(N.n >= value_cap)) fast_fail("too many values");
  V id = N.n;
  N.push(VNode{V_NAT | VF_BIG, bigs.n, 0, 0});
  M.push(VMemo{0, 0, 0, 0, 0});
  bigs.push(b);
  vt.t[i] = HTab::Slot{h, id};
  vt.added();
  return id;
}

V FK::mk_lit(u32 t, const Str* s) {
  u32 h = hfin(hstep(0x082EFA98EC4E6C89ull + t, hash_bytes(s->s, s->len, 7)));
  u32 i = h & vt.mask;
  for (;;) {
    HTab::Slot sl = vt.t[i];
    if (!sl.id) break;
    if (sl.h == h) {
      const VNode& x = N[sl.id];
      if ((x.w & 15u) == t) {
        const Str* o = strs[x.a];
        if (o == s || (o->len == s->len && memcmp(o->s, s->s, s->len) == 0)) return sl.id;
      }
    }
    i = (i + 1) & vt.mask;
  }
  if (UNLIKELY(N.n >= value_cap)) fast_fail("too many values");
  V id = N.n;
  N.push(VNode{t, strs.n, 0, 0});
  M.push(VMemo{0, 0, 0, 0, 0});
  strs.push(s);
  vt.t[i] = HTab::Slot{h, id};
  vt.added();
  return id;
}

const BN* FK::nat_bn(V v) {
  if (nat_small(v)) return bn_from_u64(arena, nat_u64(v));
  return bigs[N[v].a];
}

// ---------------------------------------------------------------------------
// Universe levels.

u32 FK::mk_levels(const Lv* ls, u32 n) {
  if (n == 0) return 0;
  u64 hh = 0x452821E638D01377ull + n;
  for (u32 i = 0; i < n; i++) hh = hstep(hh, ls[i]);
  u32 h = hfin(hh);
  u32 i = h & lt.mask;
  for (;;) {
    HTab::Slot s = lt.t[i];
    if (!s.id) break;
    if (s.h == h && LP[s.id] == n) {
      bool same = true;
      for (u32 k = 0; k < n; k++) {
        if (LP[s.id + 1 + k] != ls[k]) { same = false; break; }
      }
      if (same) return s.id;
    }
    i = (i + 1) & lt.mask;
  }
  // ls may point into LP.
  bool in_pool = ls >= LP.d && ls < LP.d + LP.n;
  size_t off = in_pool ? (size_t)(ls - LP.d) : 0;
  LP.reserve((size_t)LP.n + n + 1);
  if (in_pool) ls = LP.d + off;
  u32 id = LP.n;
  LP.d[id] = n;
  for (u32 k = 0; k < n; k++) LP.d[id + 1 + k] = ls[k];
  LP.n = id + 1 + n;
  lt.t[i] = HTab::Slot{h, id};
  lt.added();
  return id;
}

u32 FK::mk_sub(const u32* pnames, u32 n, u32 list) {
  if (UNLIKELY(LP[list] != n)) fast_fail("universe level count mismatch");
  if (n == 0) return 0;
  u64 hh = hstep(0xBE5466CF34E90C6Cull, list);
  for (u32 k = 0; k < n; k++) hh = hstep(hh, pnames[k]);
  u32 h = hfin(hh);
  u32 i = h & subt.mask;
  for (;;) {
    HTab::Slot s = subt.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const Sub& x = subs[s.id];
      if (x.list == list && x.n == n && (x.names == pnames || memcmp(x.names, pnames, (size_t)n * 4) == 0))
        return s.id;
    }
    i = (i + 1) & subt.mask;
  }
  u32 id = subs.n;
  Env root = E.n;
  E.push(EnvRow{0, 0, id, 0});
  subs.push(Sub{pnames, n, list, root});
  subt.t[i] = HTab::Slot{h, id};
  subt.added();
  return id;
}

Lv FK::lvl(u32 gid, u32 sub) {
  if (!G.level_flags[gid]) return L.import(gid);
  if (sub == 0) fast_fail("universe parameter where none is declared");
  LvSlot& s = lvc[hfin(hstep(sub, gid)) & (LVC_SIZE - 1)];
  if (s.used && s.gid == gid && s.sub == sub) return s.lv;
  Lv l = L.import(gid);
  const Sub S = subs[sub];
  if (L.undef_param(l, S.names, S.n) != NONE) fast_fail("undeclared universe parameter");
  Lv r = L.instantiate(l, S.names, LP.d + S.list + 1, S.n);
  s.gid = gid;
  s.sub = sub;
  s.lv = r;
  s.used = 1;
  return r;
}

u32 FK::lvl_list(const u32* gl, u32 sub) {
  u32 n = gl[0];
  if (n == 0) return 0;
  Lv tmp[8];
  Vec<Lv> big;
  Lv* out = tmp;
  if (n > 8) {
    big.resize(n);
    out = big.d;
  }
  for (u32 i = 0; i < n; i++) out[i] = lvl(gl[1 + i], sub);
  return mk_levels(out, n);
}

// ---------------------------------------------------------------------------
// Environments: rows (value, parent), interned. A root row stands for a
// universe substitution and holds no value.

static const u32 ENV_OPEN = 1u << 31;

Env FK::push(Env e, V v) {
  u32 h = hfin(hstep(hstep(0xC0AC29B7C97C50DDull, e), v));
  u32 i = h & et.mask;
  for (;;) {
    HTab::Slot s = et.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const EnvRow& r = E[s.id];
      if (r.parent == e && r.val == v) return s.id;
    }
    i = (i + 1) & et.mask;
  }
  if (UNLIKELY(E.n >= 0x7FFFFFF0u)) fast_fail("too many environments");
  const EnvRow p = E[e];
  u32 depth = (p.depth & ~ENV_OPEN) + 1;
  u32 open = (p.depth & ENV_OPEN) | ((N[v].w & VF_OPEN) ? ENV_OPEN : 0);
  Env id = E.n;
  E.push(EnvRow{v, e, p.sub, depth | open});
  et.t[i] = HTab::Slot{h, id};
  et.added();
  return id;
}

V FK::lookup(Env e, u32 i) {
  for (; i; i--) {
    e = E[e].parent;
    if (UNLIKELY(!e)) fast_fail("loose bound variable");
  }
  const EnvRow& r = E[e];
  if (UNLIKELY(!r.parent)) fast_fail("loose bound variable");
  if (UNLIKELY(r.val == PH)) fast_fail("a slot that should not be read was read");
  return r.val;
}

// The environment of a closure over `body`: only the slots the body reads,
// the placeholder in the others, so that equal closures are one value.
Env FK::trim(Env e, u32 body) {
  u32 w = G.nodes[body].w;
  u32 m = node_sup(w);
  u32 om = (m >> 1) & ((1u << (SUP_BITS - 1)) - 1);   // slots 0..21 of e
  bool ovf = (m & SUP_OVF) != 0;
  Env base_root = root_for(w, e);
  if (!ovf && om == 0) return base_root;
  V vals[SUP_BITS];
  u32 want = ovf ? SUP_BITS - 1 : 32 - (u32)__builtin_clz(om);
  u32 k = 0;
  Env cur = e;
  bool all_kept = true;
  while (k < want) {
    const EnvRow& r = E[cur];
    if (!r.parent) break;
    if ((om >> k) & 1u) {
      vals[k] = r.val;
    } else {
      vals[k] = PH;
      if (r.val != PH) all_kept = false;
    }
    cur = r.parent;
    k++;
  }
  if (!ovf && k < want) fast_fail("loose bound variable");
  Env r = (ovf && E[cur].parent) ? cur : base_root;
  if (r == cur && all_kept) return e;
  for (u32 i = k; i-- > 0;) r = push(r, vals[i]);
  return r;
}

// ---------------------------------------------------------------------------
// Evaluation. Nothing is reduced: an application becomes an application
// value whatever its head, a function a closure, a constant itself.

V FK::eval(u32 row, Env env) {
  const Node& n = G.nodes[row];
  u32 w = n.w;
  if ((w & 15u) == T_BVAR) return lookup(env, n.a);
  u32 sup = node_sup(w);
  Env key = env;
  if (sup == 0) {
    // A closed row has one value per universe substitution, or one in all.
    key = root_for(w, env);
    env = key;
  } else if (!(sup & 1u)) {
    // The innermost binders it does not read do not tell its values apart.
    u32 m = sup;
    do {
      Env p = E[key].parent;
      if (!p) { key = root_for(w, env); break; }
      key = p;
      m >>= 1;
    } while (!(m & 1u));
  }
  u32 hi = hfin(hstep(hstep(0x3F84D5B5B5470917ull, row), key)) & evmask;
  {
    const EvSlot& s = evc[hi];
    if (s.row == row && s.env == key) {
      st.eval_hits++;
      return s.val;
    }
  }
  V v = eval_miss(row, env);
  EvSlot& s = evc[hi];
  s.row = row;
  s.env = key;
  s.val = v;
  return v;
}

V FK::eval_miss(u32 row, Env env) {
  CHECK_STACK();
  st.evals++;
  steps++;
  const Node n = G.nodes[row];
  switch (n.w & 15u) {
    case T_SORT: return mk_sort(lvl(n.a, E[env].sub));
    case T_CONST: return mk_const(n.a, lvl_list(const_levels(n), E[env].sub));
    case T_APP: {
      u32 base = stk.n;
      u32 cur = row;
      for (;;) {
        const Node& x = G.nodes[cur];
        if ((x.w & 15u) != T_APP) break;
        stk.push(x.b);
        cur = x.a;
      }
      u32 na = stk.n - base;
      // The rows were collected last argument first.
      for (u32 i = 0, j = na - 1; i < j; i++, j--) {
        u32 t = stk[base + i];
        stk[base + i] = stk[base + j];
        stk[base + j] = t;
      }
      V h = eval(cur, env);
      for (u32 i = 0; i < na; i++) {
        V a = eval(stk[base + i], env);
        stk[base + i] = a;
      }
      V v = mk_app(h, stk.d + base, na);
      stk.n = base;
      return v;
    }
    case T_LAM: case T_PI: {
      V dom = eval(n.a, env);
      Env ce = trim(env, n.b);
      return mk_binder((n.w & 15u) == T_LAM ? V_LAM : V_PI, dom, n.b, ce);
    }
    case T_LET: {
      V ty = eval(n.a, env);
      V val = eval(n.b, env);
      V body = eval(n.c, push(env, (node_sup(G.nodes[n.c].w) & 1u) ? val : PH));
      return mk_let(ty, val, body);
    }
    case T_PROJ: {
      V s = eval(n.c, env);
      return mk_proj(n.a, n.b, s);
    }
    case T_NAT:
      if (n.w & F_X) return mk_nat_bn((const BN*)node_ptr(n));
      return mk_nat(node_u64(n));
    case T_STR: return mk_lit(V_STR, (const Str*)node_ptr(n));
    case T_BYTES: return mk_lit(V_BYTES, (const Str*)node_ptr(n));
    case T_MDATA: return eval(n.a, env);
    default: fast_fail("unexpected row");
  }
}

V FK::inst(V binder, V x) {
  const VNode n = N[binder];
  if ((n.w & 15u) == V_PILAM) {
    if (V ty = M[binder].closed_codomain()) return ty;
  }
  V body = eval(n.b, push(n.c, reads0(n.b) ? x : PH));
  if ((n.w & 15u) == V_PILAM) return infer(body, false);
  return body;
}

V FK::apply_row(u32 row, Env env, const Vec<u32>& src, u32 off, u32 n, u32* used) {
  u32 i = 0;
  while (i < n) {
    const Node& x = G.nodes[row];
    if ((x.w & 15u) != T_LAM) break;
    u32 body = x.b;
    env = push(env, reads0(body) ? src[off + i] : PH);
    row = body;
    i++;
  }
  *used = i;
  return eval(row, env);
}

// ---------------------------------------------------------------------------
// Sessions.

void FK::init() {
  names.arena = &arena;
  L.init(&names);
  vt.init(1u << 20);
  et.init(1u << 19);
  lt.init(1u << 12);
  subt.init(1u << 12);
  if (const char* s = getenv("PLU_PB")) {   // tuning: START,SHORT,EARN16
    unsigned long long x, y, z;
    if (sscanf(s, "%llu,%llu,%llu", &x, &y, &z) == 3) probe.START = x, probe.SHORT = y, probe.EARN16 = z;
  }
  // testing: a small cache forgets more, which must not change any answer
  u32 evbits = 16;
  if (const char* s = getenv("PLU_EVC")) evbits = (u32)strtoul(s, nullptr, 10);
  if (evbits > 24) evbits = 24;
  evmask = (1u << evbits) - 1;
  evc = (EvSlot*)xmalloc(((size_t)evmask + 1) * sizeof(EvSlot));
  lvc = (LvSlot*)xmalloc((size_t)LVC_SIZE * sizeof(LvSlot));
  value_limit = 1u << 19;
  if (const char* s = getenv("PLU_VALUES")) value_limit = (u32)strtoul(s, nullptr, 10);
  value_cap = 1u << 24;
  if (const char* s = getenv("PLU_VALUE_CAP")) value_cap = (u32)strtoul(s, nullptr, 10);
  step_limit = ~0ull;
  if (const char* s = getenv("PLU_STEPS")) step_limit = strtoull(s, nullptr, 10);
  reset_session();
}

void FK::reset_session() {
  st.resets++;
  st.values += N.n;
  st.envs += E.n;
  arena.reset();
  names.reset();
  L.reset();
  if (N.cap > 4 * (value_limit + 1024)) {
    // One declaration made the store large: give the memory back.
    N.release();
    M.release();
    A.release();
    E.release();
  }
  N.clear();
  M.clear();
  A.clear();
  vt.clear();
  E.clear();
  et.clear();
  LP.clear();
  lt.clear();
  subs.clear();
  subt.clear();
  bigs.clear();
  strs.clear();
  eq_yes.clear();
  eq_no.clear();
  eq_out.clear();
  unit_like.clear();
  c_major.clear();
  open_ty.clear();
  lcount.clear();
  stk.clear();
  memset((void*)lvc, 0, (size_t)LVC_SIZE * sizeof(LvSlot));
  for (u32 i = 0; i <= evmask; i++) evc[i].row = NONE;
  for (u32 i = 0; i < WKI_COUNT; i++) wkv[i] = 0;
  // value 0 is "none", value 1 the placeholder
  N.push(VNode{V_NONE, 0, 0, 0});
  M.push(VMemo{0, 0, 0, 0, 0});
  N.push(VNode{V_PH, 0, 0, 0});
  M.push(VMemo{0, 0, 0, 0, 0});
  A.push(0);
  LP.push(0);                       // the empty level list at offset 0
  E.push(EnvRow{0, 0, 0, 0});       // row 0 is "none"
  E.push(EnvRow{0, 0, 0, 0});       // the root without universe parameters
  subs.push(Sub{nullptr, 0, 0, 1});
  // The parameters every declaration's own are renamed to: names of the
  // worker's own that no file can spell.
  canon.clear();
  u32 pre = names.priv("universe");
  for (u32 i = 0; i < 64; i++) canon.push(L.param(names.num(pre, i)));
  eager_reduce = false;
}
