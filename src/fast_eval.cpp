// The fast kernel's store: interned values, universe levels, frames, and
// evaluation of the export's rows into values.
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
          "  %llu sessions, %llu of open values; %.2fM values (%.2fM open, %.0f bytes each); %.2fM steps\n",
          (unsigned long long)resets, (unsigned long long)open_resets, M(values), M(opens),
          values ? (double)units * 8 / (double)values : 0.0, M(steps));
  fprintf(stderr, "  %.2fM evaluated, %.2fM typed, %.2fM checked, %.2fM found again\n", M(evals), M(types), M(checks),
          M(hits));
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

// ---------------------------------------------------------------------------
// Values.

static const u32 LVC_BITS = 14, LVC_SIZE = 1u << LVC_BITS;

static FORCE_INLINE u64 mum(u64 a, u64 b) {
  u128 r = (u128)a * b;
  return (u64)r ^ (u64)(r >> 64);
}

// p: k words of 8 bytes
static FORCE_INLINE u64 hash_words(u32 w, const u32* p, u32 k) {
  u64 h = mum(load64(p) ^ 0x243F6A8885A308D3ull, (k > 1 ? load64(p + 2) : 0) ^ ((u64)w << 32) ^ 0x13198A2E03707344ull);
  for (u32 i = 2; i < k; i += 2)
    h = mum(load64(p + 2 * i) ^ h, (i + 1 < k ? load64(p + 2 * i + 2) : 0) ^ 0xA4093822299F31D0ull);
  return h;
}

// How many words of 8 bytes follow the head of a value's record.
u32 FK::words(V v) {
  const Val& n = at(v);
  switch (n.w & 15u) {
    case V_APP: return ((n.w >> VSUB_SHIFT) + 2) / 2;
    case V_CONST: return 2;
    case V_LAM: case V_PI: case V_PILAM: case V_RUN: {
      u64 m = reads(n.a);
      u32 k = (u32)__builtin_popcountll(m & ~(1ull << 63));
      if (m >> 63) k += far_reads(n.a)[0];
      return (k + 2) / 2;
    }
    default: return 1;
  }
}

static void tab_init(Tier& T, u32 bits) {
  T.tab = (u32*)xmalloc(((size_t)1 << bits) * 4);
  memset((void*)T.tab, 0, ((size_t)1 << bits) * 4);
  T.shift = 64 - bits;
  T.mask = (u32)(((u64)1 << bits) - 1);
  T.count = 0;
  T.grow_at = (u32)(((u64)1 << bits) * 5 / 8);
}

void FK::grow_tab(Tier& T) {
  u32 bits = 64 - T.shift;
  if (bits >= 30) fast_fail("table too large");
  u32* old = T.tab;
  const u32 cap = T.mask, count = T.count;
  tab_init(T, bits + 1);
  T.count = count;
  for (u64 j = 0; j <= cap; j++) {
    if (!old[j]) continue;
    const V v = old[j] & ID_MASK;
    u32 i = (u32)(hash_words(at(v).w, &at(v).a, words(v)) >> T.shift);
    while (T.tab[i]) i = (i + 1) & T.mask;
    T.tab[i] = old[j];
  }
  free(old);
}

void FK::clear_tier(Tier& T) {
  // One declaration may have made it large: give the memory back.
  if (T.used() > (1u << 23)) renew_pages(mem + (size_t)T.first * 8, (size_t)T.used() * 8);
  T.n = T.first;
  if (64 - T.shift > T.base_bits + 1) {
    free(T.tab);
    tab_init(T, T.base_bits);
    return;
  }
  memset((void*)T.tab, 0, ((size_t)T.mask + 1) * 4);
  T.count = 0;
}

NOINLINE V FK::add_value(Tier& T, u32 slot, u32 hbits, u32 w, const u32* p, u32 k) {
  if (UNLIKELY(T.n + 3 + k > T.lim)) fast_fail("too many values");
  const V id = T.n;
  T.n = id + 3 + k;
  char* r = mem + (size_t)id * 8;
  const u64 w0 = w, none = 0;
  memcpy(r, &w0, 8);
  memcpy(r + 8, &none, 8);
  memcpy(r + 16, &none, 8);
  for (u32 i = 0; i < k; i++) {
    u64 x = load64(p + 2 * i);
    memcpy(r + 24 + 8 * (size_t)i, &x, 8);
  }
  T.tab[slot] = id | hbits;
  if (UNLIKELY(++T.count > T.grow_at)) grow_tab(T);
  return id;
}

V FK::intern(u32 w, const u32* p, u32 k, u32 open) {
  Tier& T = tier[(open & OPEN) != 0];
  const u64 h = hash_words(w, p, k);
  const u32 hbits = (u32)h << ID_BITS;
  u32 i = (u32)(h >> T.shift);
  for (;;) {
    const u32 s = T.tab[i];
    if (!s) break;
    if (((s ^ hbits) >> ID_BITS) == 0) {
      const V id = s & ID_MASK;
      const char* r = mem + (size_t)id * 8;
      if (load32(r) == w) {
        u32 j = 0;
        while (j < k && load64(r + 24 + 8 * (size_t)j) == load64(p + 2 * j)) j++;
        if (j == k) return id;
      }
    }
    i = (i + 1) & T.mask;
  }
  return add_value(T, i, hbits, w, p, k);
}

// Which native function a constant is, of those that this export's prelude has
// been seen to define as Lean does.
static u32 native_op(u32 name) {
  const u32 fs[] = {WK.Nat_add, WK.Nat_sub, WK.Nat_mul, WK.Nat_pow, WK.Nat_gcd, WK.Nat_mod, WK.Nat_div,
                    WK.Nat_beq, WK.Nat_ble, WK.Nat_land, WK.Nat_lor, WK.Nat_xor, WK.Nat_shiftLeft,
                    WK.Nat_shiftRight};
  if (!P.nat_ok) return FK::OP_NONE;
  for (u32 i = 0; i < sizeof(fs) / sizeof(fs[0]); i++)
    if (fs[i] == name) return P.op(i) ? FK::OP_ADD + i : FK::OP_NONE;
  if (name == WK.Nat_succ) return FK::OP_SUCC;
  if (name == WK.ByteArray_size) return P.ba_size ? FK::OP_SIZE : FK::OP_NONE;
  if (name == WK.ByteArray_getAsNat) return P.ba_get ? FK::OP_GET : FK::OP_NONE;
  return FK::OP_NONE;
}

// A constant carries its declaration, and what it may do in its first word:
// both follow from the name and the levels.
V FK::mk_const(u32 name, u32 list) {
  const Decl* d = find(name);
  u32 f = 0;
  if (LIKELY(d != nullptr)) {
    if (d->kind == DK_DEF) f = LP[list] == d->nlp ? VF_DELTA : 0;
    else if (d->kind == DK_REC || d->kind == DK_QUOT) f = VF_CORE;
    else if (d->kind == DK_INDUCT) f = VF_FORMER;
  }
  if (list == 0)
    if (u32 op = native_op(name)) f |= VF_NAT | op << VSUB_SHIFT;
  const u64 ci = d ? const_info(d) : CI_KNOWN;
  alignas(8) u32 p[4] = {name, list, (u32)ci, (u32)(ci >> 32)};
  V v = intern(V_CONST | f, p, 2, 0);
  if (d) at(v).decl = (u32)(d - G.decls) + 1;
  return v;
}

static const u32 APP_INLINE = 22;   // arguments that a local array takes

V FK::mk_app(V h, const V* as, u32 n) {
  if (n == 0) return h;
  // An application never heads an application: the runs are joined.
  u32 hn = 0;
  const V* hs = nullptr;
  if (tag(h) == V_APP) {
    hn = nargs(h);
    hs = rest(h);
    h = at(h).a;
  }
  const u64 total = (u64)hn + n;
  alignas(8) u32 small[APP_INLINE + 2];
  u32* p = small;
  V* const save = fsp;
  if (UNLIKELY(total > APP_INLINE)) {
    if (total > VSUB_MAX) fast_fail("too many arguments");
    need_cells(total + 3);
    fsp -= total + 3;
    p = (u32*)(((uintptr_t)fsp + 7) & ~(uintptr_t)7);
  }
  u32 o = h, k = 0;
  p[k++] = h;
  for (u32 i = 0; i < n; i++) o |= p[k++] = as[i];
  for (u32 i = 0; i < hn; i++) o |= p[k++] = hs[i];
  p[k] = 0;
  V r = intern(V_APP | (at(h).w & VF_HEAD) | (u32)total << VSUB_SHIFT, p, (k + 1) / 2, o);
  fsp = save;
  return r;
}

V FK::mk_app_fwd(V h, const V* as, u32 n) {
  need_cells(n);
  V* const save = fsp;
  fsp -= n;
  for (u32 i = 0; i < n; i++) fsp[n - 1 - i] = as[i];
  V r = mk_app(h, fsp, n);
  fsp = save;
  return r;
}

// What the row reads of the frame, behind the row itself.
V FK::mk_closure(u32 t, u32 row, const V* top, u64 cx) {
  const u32 head_word = closure_word(t, row, cx);
  const u64 m = reads(row);
  alignas(8) u32 small[66];
  if (LIKELY(!(m >> 63))) {
    small[0] = row;
    u32 k = 1 + gather(m, top, small + 1);
    small[k] = 0;
    u32 o = 0;
    for (u32 i = 1; i < k; i++) o |= small[i];
    return intern(head_word, small, (k + 1) / 2, o);
  }
  const u32* far = far_reads(row);
  need_cells((u64)far[0] + 68);
  V* const save = fsp;
  fsp -= far[0] + 68;
  u32* p = (u32*)(((uintptr_t)fsp + 7) & ~(uintptr_t)7);
  p[0] = row;
  u32 k = 1 + gather(m & ~(1ull << 63), top, p + 1);
  for (u32 i = 1; i <= far[0]; i++) p[k++] = top[far[i]];
  p[k] = 0;
  u32 o = 0;
  for (u32 i = 1; i < k; i++) o |= p[i];
  V r = intern(head_word, p, (k + 1) / 2, o);
  fsp = save;
  return r;
}

V FK::mk_nat_bn(const BN* b) {
  if (bn_fits_u64(b)) return mk_nat(bn_low(b));
  u32 h = hfin(hstep(0xA4093822299F31D0ull, bn_hash(b)));
  u32 i = h & bigt.mask;
  for (;;) {
    HTab::Slot s = bigt.t[i];
    if (!s.id) break;
    if (s.h == h && bn_eq(bigs[s.id - 1], b)) return intern1(V_NAT | VF_BIG, s.id - 1, 0, 0);
    i = (i + 1) & bigt.mask;
  }
  bigs.push(b);
  bigt.t[i] = HTab::Slot{h, bigs.n};
  bigt.added();
  return intern1(V_NAT | VF_BIG, bigs.n - 1, 0, 0);
}

V FK::mk_lit(u32 t, const Str* s) {
  u32 h = hfin(hstep(0x082EFA98EC4E6C89ull, hash_bytes(s->s, s->len, 7)));
  u32 i = h & strt.mask;
  for (;;) {
    HTab::Slot sl = strt.t[i];
    if (!sl.id) break;
    if (sl.h == h) {
      const Str* o = strs[sl.id - 1];
      if (o == s || (o->len == s->len && memcmp(o->s, s->s, s->len) == 0)) return intern1(t, sl.id - 1, 0, 0);
    }
    i = (i + 1) & strt.mask;
  }
  strs.push(s);
  strt.t[i] = HTab::Slot{h, strs.n};
  strt.added();
  return intern1(t, strs.n - 1, 0, 0);
}

const BN* FK::nat_bn(V v) {
  if (nat_small(v)) return bn_from_u64(arena, nat_u64(v));
  return bigs[at(v).a];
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
  if (UNLIKELY(id > VSUB_MAX)) fast_fail("too many universe substitutions");
  subs.push(Sub{pnames, n, list});
  subt.t[i] = HTab::Slot{h, id};
  subt.added();
  return id;
}

Lv FK::lvl(u32 gid, u32 sub) {
  if (!G.level_flags[gid]) return L.normalize(L.import(gid));
  if (sub == 0) fast_fail("universe parameter where none is declared");
  LvSlot& s = lvc[hfin(hstep(sub, gid)) & (LVC_SIZE - 1)];
  if (s.used && s.gid == gid && s.sub == sub) return s.lv;
  Lv l = L.import(gid);
  const Sub S = subs[sub];
  if (L.undef_param(l, S.names, S.n) != NONE) fast_fail("undeclared universe parameter");
  Lv r = L.normalize(L.instantiate(l, S.names, LP.d + S.list + 1, S.n));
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

u32 FK::sub_of(V c) {
  if (u32 s = at(c).sub) return s - 1;
  const Decl* d = decl_of(c);
  if (!d) fast_fail("unknown constant");
  if (d->nlp != LP[at(c).b]) fast_fail("incorrect number of universe levels");
  u32 s = mk_sub(d->lps, d->nlp, at(c).b);
  at(c).sub = s + 1;
  return s;
}

// ---------------------------------------------------------------------------
// Which variables a row reads, for those that read one from the 23rd on. Kept
// for good, whatever values come and go: it depends on the file alone.

const FK::RdSlot* FK::wide_reads(u32 row) {
  u32 i = (row * 0x9E3779B1u) >> 7 & rd_mask;
  while (rds[i].row != NONE) {
    if (rds[i].row == row) return &rds[i];
    i = (i + 1) & rd_mask;
  }
  FK_CHECK_STACK();
  // The variables that a part reads, seen from outside `under` binders (0 or 1).
  u64 m = 0;
  Vec<u32> far, part, both;
  auto add = [&](u32 r, u32 under) {
    u64 x = node_sup(G.nodes[r].w);
    part.clear();
    if (x & SUP_OVF) {
      const RdSlot s = *wide_reads(r);
      x = s.m & ~(1ull << 63);
      if (s.m >> 63) part.append(fars.d + s.far + 1, fars[s.far]);
    }
    if (under) {
      x >>= 1;
      u32 k = 0;
      for (u32 j = 0; j < part.n; j++) {
        if (part[j] == 63) x |= 1ull << 62;
        else part[k++] = part[j] - 1;
      }
      part.n = k;
    }
    m |= x;
    if (!part.n) return;
    both.clear();
    u32 a = 0, b = 0;
    while (a < far.n || b < part.n) {
      u32 v = b >= part.n || (a < far.n && far[a] <= part[b]) ? far[a] : part[b];
      if (a < far.n && far[a] == v) a++;
      if (b < part.n && part[b] == v) b++;
      both.push(v);
    }
    far.clear();
    far.append(both.d, both.n);
  };
  const Node n = G.nodes[row];
  switch (node_tag(n.w)) {
    case T_BVAR:
      if (n.a < 63) m = 1ull << n.a;
      else far.push(n.a);
      break;
    case T_APP: add(n.a, 0); add(n.b, 0); break;
    case T_LAM: case T_PI: add(n.a, 0); add(n.b, 1); break;
    case T_LET: add(n.a, 0); add(n.b, 0); add(n.c, 1); break;
    case T_PROJ: add(n.c, 0); break;
    case T_MDATA: add(n.a, 0); break;
    default: break;
  }
  RdSlot s{m, row, 0};
  if (far.n) {
    s.m |= 1ull << 63;
    s.far = fars.n;
    fars.push(far.n);
    fars.append(far.d, far.n);
  }
  if ((u64)(rd_count + 1) * 2 > rd_mask) {
    RdSlot* old = rds;
    const u32 cap = rd_mask + 1;
    rd_mask = cap * 2 - 1;
    rds = (RdSlot*)xmalloc((size_t)cap * 2 * sizeof(RdSlot));
    memset((void*)rds, 0xFF, (size_t)cap * 2 * sizeof(RdSlot));
    for (u32 j = 0; j < cap; j++) {
      if (old[j].row == NONE) continue;
      u32 k = (old[j].row * 0x9E3779B1u) >> 7 & rd_mask;
      while (rds[k].row != NONE) k = (k + 1) & rd_mask;
      rds[k] = old[j];
    }
    free(old);
  }
  i = (row * 0x9E3779B1u) >> 7 & rd_mask;
  while (rds[i].row != NONE) i = (i + 1) & rd_mask;
  rds[i] = s;
  rd_count++;
  return &rds[i];
}

// ---------------------------------------------------------------------------
// Frames.

V* FK::grow_frame(const V* top, u64 cx, u32 more) {
  if (top == fsp) {
    need_cells(more);
    fsp -= more;
    return (V*)top;
  }
  const u32 n = (u32)(cx >> 32);
  need_cells((u64)n + more);
  V* t = fsp - n;
  for (u32 i = 0; i < n; i++) t[i] = top[i];
  fsp = t - more;
  return t;
}

V* FK::open_frame(V v, u32 more, u64* cx) {
  const Val& n = at(v);
  const u32 row = n.a;
  const V* c = rest(v);
  u64 m = reads(row);
  u32 width;
  const u32* far = nullptr;
  if (LIKELY(!(m >> 63))) {
    width = m ? 64 - (u32)__builtin_clzll(m) : 0;
  } else {
    m &= ~(1ull << 63);
    far = far_reads(row);
    width = far[far[0]] + 1;
  }
  need_cells((u64)width + more);
  V* t = fsp - width;
#ifdef PLU_DEBUG
  for (u32 i = 0; i < width; i++) t[i] = PH;
#endif
  for (; m; m &= m - 1) t[__builtin_ctzll(m)] = *c++;
  if (UNLIKELY(far != nullptr))
    for (u32 i = 1; i <= far[0]; i++) t[far[i]] = *c++;
  fsp = t - more;
  *cx = (u64)width << 32 | n.w >> VSUB_SHIFT;
  return t;
}

// ---------------------------------------------------------------------------
// Evaluation. Nothing is reduced: an application becomes an application
// value whatever its head, a function a closure, a constant itself. The one
// exception is a let, whose variable is its value.

NOINLINE V FK::eval_closed_miss(u32 row, u32 sub) {
  V v = eval_miss(row, nullptr, sub);
  C0& s = c0[slot0(row, sub, c0_bits)];
  s.row = row;
  s.sub = sub;
  s.val = v;
  return v;
}

V FK::eval_open(u32 row, const V* top, u64 cx) {
  const u32 t = G.nodes[row].w & 15u;
  if (t == T_LAM || t == T_PI) return mk_closure(t == T_LAM ? V_LAM | VF_CORE : V_PI, row, top, cx);
  return cached<VALUE>(row, top, cx);
}

template <> V FK::miss<FK::VALUE>(u32 row, const V* top, u64 cx) { return eval_miss(row, top, cx); }

V FK::eval_miss(u32 row, const V* top, u64 cx) {
  FK_CHECK_STACK();
  st.evals++;
  steps++;
  const Node& n = G.nodes[row];
  switch (n.w & 15u) {
    case T_APP: return eval_app(row, top, cx);
    case T_SORT: return mk_sort(lvl(n.a, (u32)cx));
    case T_CONST: return mk_const(n.a, lvl_list(const_levels(n), (u32)cx));
    case T_LAM: return mk_lam(row, top, cx);
    case T_PI: return mk_closure(V_PI, row, top, cx);
    case T_LET: return eval_let(row, top, cx);
    case T_PROJ: return mk_proj(n.a, n.b, eval(n.c, top, cx));
    case T_NAT:
      if (n.w & F_X) return mk_nat_bn((const BN*)node_ptr(n));
      return mk_nat(node_u64(n));
    case T_STR: return mk_lit(V_STR, (const Str*)node_ptr(n));
    case T_BYTES: return mk_lit(V_BYTES, (const Str*)node_ptr(n));
    case T_MDATA: return eval(n.a, top, cx);
    default: fast_fail("unexpected row");
  }
}

V FK::eval_app(u32 row, const V* top, u64 cx) {
  alignas(8) u32 p[APP_INLINE + 2];
  u32 n = 0, o = 0;
  const Node* x = &G.nodes[row];
  u32 fn;
  do {
    if (UNLIKELY(n == APP_INLINE)) return eval_app_long(row, top, cx);
    const V a = eval(x->b, top, cx);
    p[++n] = a;
    o |= a;
    fn = x->a;
    x = &G.nodes[fn];
  } while ((x->w & 15u) == T_APP);
  const V h = eval(fn, top, cx);
  if (UNLIKELY(tag(h) == V_APP)) return mk_app(h, p + 1, n);
  p[0] = h;
  p[n + 1] = 0;
  return intern(V_APP | (at(h).w & VF_HEAD) | n << VSUB_SHIFT, p, (n + 2) / 2, o | h);
}

NOINLINE V FK::eval_app_long(u32 row, const V* top, u64 cx) {
  u32 n = 0, fn = row;
  while (node_tag(G.nodes[fn].w) == T_APP) {
    n++;
    fn = G.nodes[fn].a;
  }
  need_cells(n);
  V* const save = fsp;
  V* as = fsp - n;
  fsp = as;
  u32 i = 0;
  for (u32 r = row; r != fn; r = G.nodes[r].a) as[i++] = eval(G.nodes[r].b, top, cx);
  V v = mk_app(eval(fn, top, cx), as, n);
  fsp = save;
  return v;
}

static FORCE_INLINE u32 LP_count(const Node* n) { return const_levels(*n)[0]; }   // of a constant's row

bool FK::is_closure_of(V v, u32 t, u32 row, const V* top, u64 cx) {
  if ((at(v).w & 15u) != (t & 15u)) return false;
  if (at(v).a == row && at(v).w == closure_word(t, row, cx)) {
    u64 m = reads(row);
    const V* c = rest(v);
    if (UNLIKELY(m >> 63)) return v == mk_closure(t, row, top, cx);
    for (; m; m &= m - 1)
      if (top[__builtin_ctzll(m)] != *c++) return false;
    return true;
  }
  // The file may have the same function twice, or with other names.
  V* const save = fsp;
  u64 cv;
  const V* tv = open_frame(v, 0, &cv);
  const bool r = same_term(at(v).a, tv, cv, row, top, cx, 0);
  fsp = save;
  return r;
}

bool FK::is_value_of(V v, u32 row, const V* top, u64 cx) {
  for (;;) {
    if (UNLIKELY(look == 0)) return false;
    look--;
    const Node* n = &G.nodes[row];
    const u32 w = n->w;
    switch (w & 15u) {
      case T_BVAR: return top[n->a] == v;
      case T_APP: {
        if (w < (1u << SUP_SHIFT) && eval(row, top, cx) == v) return true;
        // The rows of the arguments, last first, then the head's.
        u32 ar[APP_INLINE], k = 0, fn = row;
        do {
          if (UNLIKELY(k == APP_INLINE)) return eval(row, top, cx) == v;
          ar[k++] = n->b;
          fn = n->a;
          n = &G.nodes[fn];
        } while ((n->w & 15u) == T_APP);
        const u32 ht = n->w & 15u;
        const V f = tag(v) == V_APP ? at(v).a : v;
        if (ht == T_CONST && !(tag(f) == V_CONST && at(f).a == n->a)) {
          // Not the same function. The row's may be one like outParam, whose
          // value is its argument.
          const Decl* d = find(n->a);
          const u64 ci = d ? const_info(d) : 0;
          if (!(ci & CI_SELF) || k != ((ci >> CI_ARITY_SHIFT) & 127u) || LP_count(n) != d->nlp) return false;
          row = ar[k - 1 - (u32)__builtin_ctzll(~ci)];
          continue;
        }
        if (tag(v) != V_APP) return false;
        const V* as = rest(v);
        const u32 na = nargs(v);
        const V h = eval(fn, top, cx);
        u64 skip = 0;
        if (LIKELY(na == k)) {
          if (h != f && !known_eq(h, f)) return false;
          if (ht == T_CONST) skip = skip_args(v);
        } else {
          // The head's value may bring arguments of its own.
          if (tag(h) != V_APP || nargs(h) + k != na || at(h).a != f) return false;
          if (memcmp(rest(h), as + k, (size_t)(na - k) * 4) != 0) return false;
        }
        for (u32 i = 0; i < k; i++) {
          if (skipped(skip, k, i) || is_value_of(as[i], ar[i], top, cx)) continue;
          // Not that very term, but perhaps one that has been found equal.
          if (look == 0 || !known_eq(as[i], eval(ar[i], top, cx))) return false;
        }
        return true;
      }
      case T_LAM: return is_closure_of(v, V_LAM | VF_CORE, row, top, cx);
      case T_PI: return is_closure_of(v, V_PI, row, top, cx);
      case T_PROJ:
        if (tag(v) != V_PROJ || at(v).a != n->a || field(v) != n->b) return false;
        row = n->c;
        v = at(v).b;
        continue;
      case T_MDATA: row = n->a; continue;
      default: return eval(row, top, cx) == v;
    }
  }
}

// Variables below `under` are bound by binders that both have been taken
// through; ta and tb point as if they had cells for these too, which nobody
// may read.
bool FK::same_term(u32 ra, const V* ta, u64 ca, u32 rb, const V* tb, u64 cb, u32 under) {
  for (;;) {
    if (UNLIKELY(look == 0)) return false;
    look--;
    const Node* a = &G.nodes[ra];
    const Node* b = &G.nodes[rb];
    const u32 x = a->w & 15u, y = b->w & 15u;
    if (x == T_BVAR || y == T_BVAR) {
      const bool in_a = x == T_BVAR && a->a < under, in_b = y == T_BVAR && b->a < under;
      if (in_a || in_b) return in_a && in_b && a->a == b->a;
      if (x == y) return ta[a->a] == tb[b->a];
      // A value, against a row that must not mention what is bound in here.
      const u32 row = x == T_BVAR ? rb : ra;
      if (under && (under > 62 || (reads(row) & ((1ull << under) - 1)))) return false;
      return x == T_BVAR ? is_value_of(ta[a->a], rb, tb, cb) : is_value_of(tb[b->a], ra, ta, ca);
    }
    if (ra == rb && (!(a->w & F_LPARAM) || (u32)ca == (u32)cb)) {
      u64 m = reads(ra);
      if (!(m >> 63) && under < 63) {
        for (m = m >> under << under; m; m &= m - 1) {
          const u32 i = (u32)__builtin_ctzll(m);
          if (ta[i] != tb[i]) return false;
        }
        return true;
      }
    }
    if (x == T_MDATA) {
      ra = a->a;
      continue;
    }
    if (y == T_MDATA) {
      rb = b->a;
      continue;
    }
    if (x != y) return false;
    switch (x) {
      case T_APP:
        if (!same_term(a->b, ta, ca, b->b, tb, cb, under)) return false;
        ra = a->a;
        rb = b->a;
        continue;
      case T_LAM: case T_PI:
        if (!same_term(a->a, ta, ca, b->a, tb, cb, under)) return false;
        ra = a->b;
        rb = b->b;
        ta--;
        tb--;
        ca += CELL;
        cb += CELL;
        under++;
        continue;
      case T_PROJ:
        if (a->a != b->a || a->b != b->b) return false;
        ra = a->c;
        rb = b->c;
        continue;
      case T_LET: return false;
      default: return eval(ra, ta, ca) == eval(rb, tb, cb);   // constants, sorts, literals
    }
  }
}

V FK::eval_let(u32 row, const V* top, u64 cx) {
  u32 depth = 0;
  for (u32 r = row; node_tag(G.nodes[r].w) == T_LET; r = G.nodes[r].c) depth++;
  V* const save = fsp;
  V* t = grow_frame(top, cx, depth);
  do {
    const Node& n = G.nodes[row];
    const V x = reads0(n.c) ? eval(n.b, t, cx) : PH;
    *--t = x;
    cx += CELL;
    row = n.c;
  } while (node_tag(G.nodes[row].w) == T_LET);
  V v = eval(row, t, cx);
  fsp = save;
  return v;
}

V FK::eval_call(u32 row, u32 sub, const V* as, u32 n, u32* used) {
  need_closed(row);
  u32 k = 0;
  while (k < n && node_tag(G.nodes[row].w) == T_LAM) {
    row = G.nodes[row].b;
    k++;
  }
  *used = k;
  // The arguments lie as a frame does.
  return eval(row, as + (n - k), (u64)k << 32 | sub);
}

V FK::dom_miss(V b) {
  V* const save = fsp;
  u64 cx;
  V* t = open_frame(b, 0, &cx);
  V d = eval(G.nodes[at(b).a].a, t, cx);
  fsp = save;
  at(b).dom = keep(b, d);
  return d;
}

V FK::inst(V b, V x) {
  if (V c = at(b).cod) return c;
  const u32 body = body_row(b);
  const bool r0 = reads0(body);
  V* const save = fsp;
  u64 cx;
  V* t = open_frame(b, 1, &cx);
  *--t = r0 ? x : PH;
  cx += CELL;
  V r = tag(b) == V_PILAM ? type_row<false>(body, t, cx) : eval(body, t, cx);
  fsp = save;
  if (!r0) at(b).cod = keep(b, r);
  return r;
}

// ---------------------------------------------------------------------------
// Sessions.

void FK::init() {
  stack_limit = g_stack_limit;
  names.arena = &arena;
  L.init(&names);
  mem = (char*)reserve_pages(((size_t)1 << ID_BITS) * 8);
  tier[0].first = 8;            // below: "none" and the placeholder
  tier[0].lim = OPEN;
  tier[1].first = OPEN;
  tier[1].lim = 1u << ID_BITS;
  tier[0].base_bits = 20;
  tier[1].base_bits = 18;
  for (Tier& T : tier) {
    tab_init(T, T.base_bits);
    T.n = T.first;
  }
  at(PH).w = V_PH;
  const size_t cells = (size_t)1 << 26;
  fbase = (V*)reserve_pages(cells * sizeof(V));
  fend = fbase + cells;
  fsp = fend;
  lt.init(1u << 12);
  subt.init(1u << 12);
  bigt.init(1u << 8);
  strt.init(1u << 8);
  rd_mask = (1u << 12) - 1;
  rds = (RdSlot*)xmalloc(((size_t)rd_mask + 1) * sizeof(RdSlot));
  memset((void*)rds, 0xFF, ((size_t)rd_mask + 1) * sizeof(RdSlot));
  if (const char* s = getenv("PLU_PB")) {   // tuning: START,SHORT,EARN16
    unsigned long long x, y, z;
    if (sscanf(s, "%llu,%llu,%llu", &x, &y, &z) == 3) probe.START = x, probe.SHORT = y, probe.EARN16 = z;
  }
  // testing: small caches forget more, which must not change any answer
  if (const char* s = getenv("PLU_EVC")) {
    unsigned x, y, z;
    int k = sscanf(s, "%u,%u,%u", &x, &y, &z);
    if (k == 1) y = z = x;
    if (k == 1 || k == 3) {
      c0_bits = x < 1 ? 1 : x > 24 ? 24 : x;
      c6_bits = y < 1 ? 1 : y > 24 ? 24 : y;
      c14_bits = z < 1 ? 1 : z > 24 ? 24 : z;
    }
  }
  c0 = (C0*)xmalloc(sizeof(C0) << c0_bits);
  t0 = (C0*)xmalloc(sizeof(C0) << c0_bits);
  c6 = (C6*)reserve_pages(sizeof(C6) << c6_bits);
  c14 = (C14*)reserve_pages(sizeof(C14) << c14_bits);
  lvc = (LvSlot*)xmalloc((size_t)LVC_SIZE * sizeof(LvSlot));
  closed_limit = 3u << 20;      // 24 MB
  open_limit = 3u << 18;        // 6 MB
  if (const char* s = getenv("PLU_VALUES")) {   // in units of 8 bytes: closed,open
    unsigned x, y;
    int k = sscanf(s, "%u,%u", &x, &y);
    if (k >= 1) closed_limit = x;
    if (k >= 1) open_limit = k == 2 ? y : x;
  }
  if (const char* s = getenv("PLU_VALUE_CAP")) {
    u32 cap = (u32)strtoul(s, nullptr, 10);
    if (cap < OPEN - 8) {
      tier[0].lim = tier[0].first + cap;
      tier[1].lim = tier[1].first + cap;
    }
  }
  step_limit = ~0ull;
  if (const char* s = getenv("PLU_STEPS")) step_limit = strtoull(s, nullptr, 10);
  reset_session();
}

// Drop the values that mention a local, and all that names one.
void FK::reset_open() {
  Tier& T = tier[1];
  st.open_resets++;
  st.values += T.count;
  st.opens += T.count;
  st.units += T.used();
  clear_tier(T);
  memset((void*)c6, 0xFF, sizeof(C6) << c6_bits);
  memset((void*)c14, 0xFF, sizeof(C14) << c14_bits);
  eq_yes[1].clear();
  unit_like[1].clear();
  eq_no.clear();
  eq_out.clear();
  open_ty.clear();
  lcount.clear();
}

void FK::reset_session() {
  st.resets++;
  reset_open();
  st.values += tier[0].count;
  st.units += tier[0].used();
  clear_tier(tier[0]);
  arena.reset();
  names.reset();
  L.reset();
  LP.clear();
  lt.clear();
  subs.clear();
  subt.clear();
  bigs.clear();
  strs.clear();
  bigt.clear();
  strt.clear();
  eq_yes[0].clear();
  unit_like[0].clear();
  c_major.clear();
  stk.clear();
  memset((void*)c0, 0xFF, sizeof(C0) << c0_bits);
  memset((void*)t0, 0xFF, sizeof(C0) << c0_bits);
  memset((void*)lvc, 0, (size_t)LVC_SIZE * sizeof(LvSlot));
  for (u32 i = 0; i < WKI_COUNT; i++) wkv[i] = 0;
  if (rd_count > (1u << 18)) {
    memset((void*)rds, 0xFF, ((size_t)rd_mask + 1) * sizeof(RdSlot));
    rd_count = 0;
    fars.clear();
  }
  LP.push(0);                       // the empty level list at offset 0
  subs.push(Sub{nullptr, 0, 0});
  // The parameters every declaration's own are renamed to: names of the
  // worker's own that no file can spell.
  canon.clear();
  u32 pre = names.priv("universe");
  for (u32 i = 0; i < 64; i++) canon.push(L.param(names.num(pre, i)));
  eager_reduce = false;
}
