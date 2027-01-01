// The fast kernel's store: interned values, universe levels, frames, and
// evaluation of the export's rows into values.
#include "fast.h"
#include "ref.h"

void fast_fail(const char* why) noexcept { leave(g_escape, why); }

void FK::out_of_steps() noexcept {
  if (steps > steps_in_all()) fast_fail("step budget");
  leave(run_out, "budget");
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
    xfree(t);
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
  xfree(old);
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

static const u32 LARGE_UNITS = 1u << 18;   // 2 MB
static const size_t VALUE_BYTES = ((size_t)1 << ID_BITS) * 8;
static const size_t LINE_BYTES = sizeof(NearLine) << (ID_BITS - LINE_SHIFT);
static const size_t BLOCK_BYTES = sizeof(NearLine) * BLOCK_LINES;

// How many words of 8 bytes follow the head of a value's record.
u32 FK::words(V v) {
  const Val& n = at(v);
  switch (n.w & 15u) {
    case V_APP: return ((n.w >> VSUB_SHIFT) + 2) / 2;
    case V_CONST: return 2;
    case V_LAM: case V_PI: case V_PILAM: case V_RUN: {
      u64 m = reads(n.a);
      u32 k = (u32)__builtin_popcountll(m & ~RD_MORE);
      if (m & RD_MORE) {
        const RdSlot& s = *wide_reads(n.a);
        for (u32 i = 1; i < RD_MASKS; i++) k += (u32)__builtin_popcountll(s.m[i] & ~RD_MORE);
        k += far_list(s)[0];
      }
      return (k + 2) / 2;
    }
    default: return 1;
  }
}

static void tab_init(Tier& T, u32 bits) {
  T.tab = (u32*)xmalloc(((size_t)1 << bits) * 4);
  tell_area("table", T.tab, ((size_t)1 << bits) * 4);
  memset((void*)T.tab, 0, ((size_t)1 << bits) * 4);
  T.shift = 32 - bits;
  T.mask = (u32)(((u64)1 << bits) - 1);
  T.count = 0;
  T.grow_at = (u32)(((u64)1 << bits) * 5 / 8);
}

void FK::grow_tab(Tier& T) {
  u32 bits = 32 - T.shift;
  if (bits >= 30) fast_fail("table too large");
  u32* old = T.tab;
  const u32 cap = T.mask, count = T.count;
  tab_init(T, bits + 1);
  T.count = count;
  for (u64 j = 0; j <= cap; j++) {
    // The values lie anywhere, and so do the rows that some of them name.
    const auto ahead = [&](u32 i) { return (const Val*)(mem + (size_t)(old[j + i] & ID_MASK) * 8); };
    if (j + 24 <= cap) __builtin_prefetch(ahead(24));
    if (j + 12 <= cap) G.nodes.fetch(ahead(12)->a);
    if (!old[j]) continue;
    u32 i = hash_of(old[j] & ID_MASK) >> T.shift;
    while (T.tab[i]) i = (i + 1) & T.mask;
    T.tab[i] = old[j];
  }
  xfree(old);
}

// The lines for values whose newest part is one of the units from..to-1, and at
// least one: that of `from` is looked at before there is any value.
static size_t lines_between(u32 from, u32 to) {
  return ((to > from ? to - 1 : from) >> LINE_SHIFT) - (from >> LINE_SHIFT) + 1;
}

void FK::clear_tier(Tier& T) {
  NearLine* const lines = near_lines + (T.first >> LINE_SHIFT);
  const size_t nlines = lines_between(T.first, T.n);
  if (T.used() > large) {
    // One declaration made it large: give the memory back. The first line is
    // read before there is a value, so it is written to at once: see
    // populate_pages.
    renew_pages(mem + (size_t)T.first * 8, (size_t)T.used() * 8);
    renew_pages(lines, nlines * sizeof(NearLine));
    memset((void*)lines, 0, sizeof(NearLine));
    T.lim = T.first;
  } else {
    memset((void*)lines, 0, nlines * sizeof(NearLine));
  }
#ifdef PLU_DEBUG
  // What a line kept would be the name of a value that is no more.
  for (size_t i = 0; i < nlines; i++) CHECK(lines[i].n == 0);
#endif
  if (T.nblocks > large >> 6) renew_pages(T.blocks, (size_t)T.nblocks * sizeof(NearLine));
  T.n = T.first;
  T.made = 0;
  T.nblocks = 0;
  // The table is to be as large as what was in it needs, and no larger: with few
  // entries among very many places each would be in no cache.
  u32 bits = T.base_bits;
  while (bits + 1 < 32 - T.shift && T.count > ((u64)5 << bits) / 16) bits++;
  if (bits + 1 < 32 - T.shift) {
    xfree(T.tab);
    tab_init(T, bits);
    return;
  }
  memset((void*)T.tab, 0, ((size_t)T.mask + 1) * 4);
  T.count = 0;
}

// The memory of the next records, one large page at a time. Who reads a record
// by vectors reads a little of what comes after it, and a page that is read
// before it is written costs dearly: see populate_pages.
NOINLINE void FK::more_room(Tier& T, u32 units) {
  if (T.lim != T.first) {
    if (modest) large_pages();
    if (T.lim - T.first > LARGE_UNITS / 2) full_caches();   // there is much to compute
  }
  if (T.n + units > T.end) fast_fail("too many values");
  u32 to = (T.n + units + LARGE_UNITS - 1) & ~(LARGE_UNITS - 1);
  if (to > T.end) to = T.end;
  populate_pages(mem + (size_t)T.lim * 8, (size_t)(to - T.lim) * 8);
  populate_pages(near_lines + (T.lim >> LINE_SHIFT), lines_between(T.lim, to) * sizeof(NearLine));
  T.lim = to;
}

// So many units behind a record's own can be written and read.
static const u32 AHEAD = 12;
// Four words are copied whether there are so many or not: the next record
// overwrites them.
FORCE_INLINE V FK::add_value(Tier& T, u32 w, const u64* q, u32 k) {
  if (UNLIKELY(T.n + AHEAD + k > T.lim)) more_room(T, AHEAD + k);
  const V id = T.n;
  T.n = id + 3 + k;
  u64* r = (u64*)(mem + (size_t)id * 8);
  r[0] = w;
  r[1] = 0;
  r[2] = 0;
  vec::copy_words(r + 3, q);
  for (u32 i = vec::AT_ONCE; UNLIKELY(i < k); i++) r[3 + i] = q[i];
  ask_for_room(id);
  COUNT(T.made);
  return id;
}

// The tag is the hash's lowest eight bits, and those from bit 13 on tell the
// place in a block. In places that are not in use there are zeros: the record
// of number 0 is none, and equal to no other.
FORCE_INLINE V FK::find_near(const NearLine& L, u32 h, u32 w, const u64* q, u32 k) const {
  const u64 places = ((u64)1 << NearLine::PLACES * vec::STEP) - 1;
  for (u64 m = vec::which(L.tag, (u8)h) & places; m; m &= m - 1) {
    const V id = L.id[(u32)__builtin_ctzll(m) / vec::STEP];
    if (is_value(id, w, q, k)) return id;
  }
  return 0;
}
FORCE_INLINE void FK::put_near(NearLine& L, u32 h, V id) {
#if VEC_WIDE
  // The tags are read together with n, so they are written together (see vec.h).
  const u32 n = L.n;
  const __m128i x = _mm_mask_mov_epi8(_mm_load_si128((const __m128i*)L.tag), (__mmask16)(1u << n), _mm_set1_epi8((char)h));
  _mm_store_si128((__m128i*)L.tag, _mm_add_epi32(x, _mm_setr_epi32(0, 0, 0, 1)));
#else
  const u32 n = L.n++;
  L.tag[n] = (u8)h;
#endif
  L.id[n] = id;
}
static FORCE_INLINE NearLine& block_line(Tier& T, u32 n, u32 h) {
  return T.blocks[(n >> 9) + (h >> 13 & ((1u << (n >> 4 & 31u)) - 1))];
}

FORCE_INLINE V FK::intern_here(u32 w, const u64* q, u32 k, V newest) {
  Tier& T = tier[newest >= OPEN];
  const u32 h = vec::hash_words(w, q, k);
  if (UNLIKELY(newest <= PH)) return intern_far(T, h, w, q, k);
  NearLine& L = near_lines[newest >> LINE_SHIFT];
  if (const V id = find_near(L, h, w, q, k)) return id;
  if (UNLIKELY(L.n >= NearLine::PLACES)) return intern_block(T, L, h, w, q, k);
  const V id = add_value(T, w, q, k);
  put_near(L, h, id);
  return id;
}
V FK::intern(u32 w, const u64* q, u32 k, V newest) { return intern_here(w, q, k, newest); }
// The line L is full, and does not have the value.
NOINLINE V FK::intern_block(Tier& T, NearLine& L, u32 h, u32 w, const u64* q, u32 k) {
  for (;;) {
    if (LIKELY(L.n >> 4)) {
      NearLine& B = block_line(T, L.n, h);
      if (const V id = find_near(B, h, w, q, k)) return id;
      if (LIKELY(B.n < NearLine::PLACES)) {
        const V id = add_value(T, w, q, k);
        put_near(B, h, id);
        return id;
      }
    }
    if (!larger_block(T, L)) return intern_far(T, h, w, q, k);
  }
}
// A block for L, or one of four times as many lines in place of the one it
// has. What was in one line goes to four, and so there is room.
NOINLINE bool FK::larger_block(Tier& T, NearLine& L) {
  const u32 had = L.n, bits = (had >> 4 & 31u) + 2, lines = 1u << bits;
  if (bits > BLOCK_BITS || T.nblocks + lines > BLOCK_LINES) return false;
  NearLine* const to = T.blocks + T.nblocks;
  memset((void*)to, 0, lines * sizeof(NearLine));
  L.n = (had & 15u) | bits << 4 | T.nblocks << 9;
  T.nblocks += lines;
  if (!(had >> 4)) return true;
  const NearLine* const from = T.blocks + (had >> 9);
  for (u32 i = 0; i < lines / 4; i++) {
    for (u32 j = 0; j < from[i].n; j++) {
      const V id = from[i].id[j];
      const u32 h = hash_of(id);
      put_near(block_line(T, L.n, h), h, id);
    }
  }
  return true;
}

#if VEC_WIDE
FORCE_INLINE bool FK::is_cells(V id, u32 w, __m512i r, u32 n) const {
  const char* const p = mem + (size_t)id * 8;
  if (UNLIKELY(load32(p) != w)) return false;
  u32 differ = _mm256_cmpneq_epi32_mask(_mm512_castsi512_si256(r), vec::four_words(p + 24));
  if (UNLIKELY(n > 8)) differ |= (u32)_mm256_cmpneq_epi32_mask(_mm512_extracti64x4_epi64(r, 1), vec::four_words(p + 56)) << 8;
  return !_bzhi_u32(differ, n);
}
FORCE_INLINE V FK::find_cells(const NearLine& L, u32 h, u32 w, __m512i r, u32 n) const {
  const __m128i tags = _mm_load_si128((const __m128i*)L.tag);
  for (u32 m = (u32)_mm_cmpeq_epi8_mask(tags, _mm_set1_epi8((char)h)) & 0xFFFu; m; m &= m - 1) {
    const V id = L.id[__builtin_ctz(m)];
    if (LIKELY(is_cells(id, w, r, n))) return id;
  }
  return 0;
}
// All sixteen cells are written: the next record overwrites what is too much.
FORCE_INLINE V FK::add_cells(Tier& T, u32 w, __m512i r, u32 n) {
  const u32 k = (n + 1) / 2;
  if (UNLIKELY(T.n + AHEAD + k > T.lim)) more_room(T, AHEAD + k);
  const V id = T.n;
  T.n = id + 3 + k;
  char* const p = mem + (size_t)id * 8;
  _mm256_storeu_si256((__m256i*)p, _mm256_zextsi128_si256(_mm_cvtsi32_si128((int)w)));
  _mm512_storeu_si512(p + 24, r);
  ask_for_room(id);
  COUNT(T.made);
  return id;
}
FORCE_INLINE V FK::intern_cells(u32 w, __m512i r, u32 n, V newest) {
  if (UNLIKELY(newest <= PH)) return intern_cells_far(w, r, n, newest);
  const u32 h = vec::hash_cells(w, r);
  NearLine& L = near_lines[newest >> LINE_SHIFT];
  if (const V id = find_cells(L, h, w, r, n)) return id;
  if (UNLIKELY(L.n >= NearLine::PLACES)) return intern_cells_block(L, h, w, r, n, newest);
  const V id = add_cells(tier[newest >= OPEN], w, r, n);
  put_near(L, h, id);
  return id;
}
// The line L is full, and does not have the value.
NOINLINE V FK::intern_cells_block(NearLine& L, u32 h, u32 w, __m512i r, u32 n, V newest) {
  Tier& T = tier[newest >= OPEN];
  for (;;) {
    if (LIKELY(L.n >> 4)) {
      NearLine& B = block_line(T, L.n, h);
      if (const V id = find_cells(B, h, w, r, n)) return id;
      if (LIKELY(B.n < NearLine::PLACES)) {
        const V id = add_cells(T, w, r, n);
        put_near(B, h, id);
        return id;
      }
    }
    if (!larger_block(T, L)) return intern_cells_far(w, r, n, newest);
  }
}
NOINLINE V FK::intern_cells_far(u32 w, __m512i r, u32 n, V newest) {
  Tier& T = tier[newest >= OPEN];
  const u32 h = vec::hash_cells(w, r), hbits = h << ID_BITS;
  u32 i = h >> T.shift;
  for (;;) {
    const u32 s = T.tab[i];
    if (!s) break;
    if (((s ^ hbits) >> ID_BITS) == 0 && is_cells(s & ID_MASK, w, r, n)) return s & ID_MASK;
    i = (i + 1) & T.mask;
  }
  return put_far(T, i, hbits, add_cells(T, w, r, n));
}
NOINLINE V FK::intern1(u32 w, u32 a, u32 b, V newest) {
  return intern_cells(w, _mm512_zextsi128_si512(_mm_cvtsi64_si128((long long)two(a, b))), 2, newest);
}
#endif

NOINLINE V FK::intern_far(Tier& T, u32 h, u32 w, const u64* q, u32 k) {
  const u32 hbits = h << ID_BITS;
  u32 i = h >> T.shift;
  for (;;) {
    const u32 s = T.tab[i];
    if (!s) break;
    if (((s ^ hbits) >> ID_BITS) == 0 && is_value(s & ID_MASK, w, q, k)) return s & ID_MASK;
    i = (i + 1) & T.mask;
  }
  return put_far(T, i, hbits, add_value(T, w, q, k));
}
V FK::put_far(Tier& T, u32 i, u32 hbits, V id) {
  T.tab[i] = id | hbits;
  if (UNLIKELY(++T.count > T.grow_at)) grow_tab(T);
  return id;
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
// both follow from the name and the levels. So it is found by these, and the
// declaration is looked at only for a new one.
static FORCE_INLINE u32 const_hash(u64 name_list) {
#if VEC_WIDE
  return vec::hash_cells(V_CONST, _mm512_zextsi128_si512(_mm_cvtsi64_si128((long long)name_list)));
#else
  const u64 q[vec::AT_ONCE] = {name_list};
  return vec::hash_words(V_CONST, q, 1);
#endif
}
u32 FK::hash_of(V v) {
  const Val& n = at(v);
  if ((n.w & 15u) == V_CONST) return const_hash(load64(&n.a));
  const u32 k = words(v);
#if VEC_WIDE
  if (LIKELY(k <= 8)) return vec::hash_cells(n.w, content(v, 2 * k));
#endif
  if (k >= vec::AT_ONCE) return vec::hash_words(n.w, (const u64*)&n.a, k);
  u64 q[vec::AT_ONCE] = {};
  memcpy(q, &n.a, 8 * (size_t)k);
  return vec::hash_words(n.w, q, k);
}
// Three of eight that come here are new, and what they need of their declaration
// is then in no cache. It is fetched side by side.
V FK::mk_const_miss(u32 name, u32 list) {
  if (LIKELY(name < G.nnames)) __builtin_prefetch(&G.decl_of_name[name]);
  Tier& T = tier[0];
  const u64 first = two(name, list);
  const u32 h = const_hash(first), hbits = h << ID_BITS;
  u32 i = h >> T.shift;
  for (;;) {
    const u32 s = T.tab[i];
    if (!s) break;
    const V id = s & ID_MASK;
    if (((s ^ hbits) >> ID_BITS) == 0 && load64(&at(id).a) == first && tag(id) == V_CONST) {
      const_place(under(name, list)) = ConstSlot{under(name, list), id, 0};
      return id;
    }
    i = (i + 1) & T.mask;
  }
  if (LIKELY(name < G.nnames)) {
    const u32 di = G.decl_at(name);
    if (LIKELY(di != NONE)) {
      __builtin_prefetch(&G.decls[di]);
      fetch_const_info(di);
    }
  }
  const Decl* d = find(name);
  u32 f = 0;
  if (LIKELY(d != nullptr)) {
    if (d->kind == DK_DEF) f = LP[list] == d->nlp ? VF_DELTA : 0;
    else if (d->kind == DK_REC || d->kind == DK_QUOT) f = VF_CORE;
    else if (d->kind == DK_INDUCT) f = VF_FORMER;
  }
  const u64 ci = d ? const_info(d) : CI_KNOWN | CI_NATIVE;
  if (UNLIKELY(ci & CI_NATIVE) && list == 0)
    if (u32 op = native_op(name)) f |= VF_NAT | op << VSUB_SHIFT;
#if VEC_WIDE
  const V id = add_cells(T, V_CONST | f, _mm512_zextsi128_si512(_mm_set_epi64x((long long)ci, (long long)first)), 4);
#else
  const u64 q[vec::AT_ONCE] = {first, ci};
  const V id = add_value(T, V_CONST | f, q, 2);
#endif
  const V v = put_far(T, i, hbits, id);
  if (d) at(v).decl = (u32)(d - G.decls) + 1;
  const_place(under(name, list)) = ConstSlot{under(name, list), v, 0};
  return v;
}
NOINLINE V FK::eval_const_miss(u32 row, u32 sub) {
  const Row& n = G.nodes[row];
  const V v = mk_const(n.a, lvl_list(const_levels(n), sub));
  named_place(under(row, sub)) = NamedSlot{under(row, sub), v | (at(v).w & VF_HEAD) << HEAD_SHIFT, 0};
  return v;
}
NOINLINE V FK::type_const_miss(u32 row, u32 sub) {
  const u64 key = under(row, sub);
  const V r = type_of(eval_const(row, G.nodes[row], sub));
  // To find the type may have taken other constants, and one of them the place.
  NamedSlot& s = named_place(key);
  if (LIKELY(s.key == key)) s.typ = r;
  return r;
}

static const u32 APP_INLINE = 22;   // arguments that a local array takes

V FK::mk_app(V h, const V* as, u32 n) {
  if (n == 0) return h;
  if (tag(h) == V_LAM) return apply(h, as, n);
  return mk_app_value(h, as, n);
}

// By itself, so that its arrays are not on the stack while a body is evaluated.
NOINLINE V FK::mk_app_value(V h, const V* as, u32 n) {
  // An application never heads an application: the runs are joined.
  u32 hn = 0;
  const V* hs = nullptr;
  [[maybe_unused]] const V whole = h;
  if (tag(h) == V_APP) {
    hn = nargs(h);
    hs = rest(h);
    h = at(h).a;
  }
  const u64 total = (u64)hn + n;
  const u32 word = V_APP | (at(h).w & VF_HEAD) | (u32)total << VSUB_SHIFT;
#if VEC_WIDE
  if (LIKELY(total < 16)) {
    const __m512i behind = hn ? vec::behind_first(content(whole, hn + 1)) : _mm512_setzero_si512();
    const __m512i r = vec::in_front(h, _mm512_mask_expand_epi32(vec::block(as), (__mmask16)(0xFFFFu << n), behind));
    return intern_cells(word, r, (u32)total + 1, vec::greatest(r));
  }
#endif
  if (LIKELY(total == n && n <= APP_INLINE)) {
    // Two arguments to a word, the first with the head.
    u64 q[(APP_INLINE + SPARE) / 2 + 1];
    q[1] = q[2] = q[3] = 0;
    q[0] = two(h, as[0]);
    const u32 full = (n - 1) / 2;
    for (u32 j = 0; j < full; j++) q[1 + j] = load64(as + 2 * j + 1);
    if (!(n & 1)) q[1 + full] = as[n - 1];
    V newest = h;
    for (u32 j = 0; j < n; j++) newest = as[j] > newest ? as[j] : newest;
    return intern(word, q, (n + 2) / 2, newest);
  }
  alignas(8) u32 small[APP_INLINE + 2 + SPARE];
  u32* p = small;
  V* const save = fsp;
  if (UNLIKELY(total > APP_INLINE)) {
    if (total > VSUB_MAX) fast_fail("too many arguments");
    need_cells(total + 3 + 2 * SPARE);
    fsp -= total + 3 + 2 * SPARE;
    p = (u32*)(((uintptr_t)fsp + 7) & ~(uintptr_t)7);
  }
  u32 k = 0;
  p[k++] = h;
  for (u32 i = 0; i < n; i++) p[k++] = as[i];
  for (u32 i = 0; i < hn; i++) p[k++] = hs[i];
  memset(p + k, 0, 8 * vec::AT_ONCE);
  V newest = 0;
  for (u32 i = 0; i < k; i++) newest = p[i] > newest ? p[i] : newest;
  V r = intern(word, (const u64*)p, (k + 1) / 2, newest);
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
#if VEC_WIDE
  const u32 n = (u32)vec::count(m) + 1;
  if (LIKELY(!(m >> 63) && n <= 16)) {
    const __m512i r = vec::collect_cells(m, top);
    return intern_cells(head_word, vec::in_front(first_copy(row), r), n, vec::greatest(r));
  }
#endif
  if (LIKELY(!(m >> 63))) {
    u32* const small = gathered;
    small[0] = first_copy(row);
    u32 k = 1;
    V newest = 0;
    if (LIKELY(m != 0)) k += vec::collect(m, top, small + 1, &newest);   // and zeros behind
    else memset(small + 1, 0, 8 * vec::AT_ONCE);
    small[k] = 0;
    return intern(head_word, (const u64*)small, (k + 1) / 2, newest);
  }
  const RdSlot& s = *wide_reads(row);
  const u32* far = far_list(s);
  const u32 room = far[0] + RD_LISTED + 4 * SPARE;
  need_cells(room);
  V* const save = fsp;
  fsp -= room;
  u32* p = (u32*)(((uintptr_t)fsp + 7) & ~(uintptr_t)7);
  p[0] = row;   // rows that read this far have no copies
  u32 k = 1;
  for (u32 i = 0; i < RD_MASKS; i++) k += vec::collect(s.m[i] & ~RD_MORE, top + 63 * i, p + k);
  for (u32 i = 1; i <= far[0]; i++) p[k++] = top[far[i]];
  memset(p + k, 0, 8 * vec::AT_ONCE);
  V newest = 0;
  for (u32 i = 1; i < k; i++) newest = p[i] > newest ? p[i] : newest;
  V r = intern(head_word, (const u64*)p, (k + 1) / 2, newest);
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
  // Lists of parameters are nearly always the same if they are equal.
  u32 h = hfin(hstep(hstep(0xBE5466CF34E90C6Cull, list), (u64)(uintptr_t)pnames));
  u32 i = h & subt.mask;
  for (;;) {
    HTab::Slot s = subt.t[i];
    if (!s.id) break;
    if (s.h == h) {
      const Sub& x = subs[s.id];
      if (x.list == list && x.names == pnames && x.n == n) return s.id;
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
  const LevelEnt& e = G.levels[gid];
  if (LIKELY(e.kind == L_PARAM)) {
    const Sub& S = subs[sub];
    for (u32 i = 0; i < S.n; i++) {
      if (S.names[i] == e.a) {
        const Lv r = LP.d[S.list + 1 + i];
        DCHECK(L.normalize(r) == r);
        return r;
      }
    }
    fast_fail("undeclared universe parameter");
  }
  if (!(G.level_flags[gid] & LV_PARAM)) return L.normalize(L.import(gid));
  if (sub == 0) fast_fail("universe parameter where none is declared");
  LvSlot& s = lvc[spot((u64)sub << 32 | gid, drop.level)];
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

NOINLINE u32 FK::lvl_list_miss(const u32* gl, u32 sub) {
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
  const u32 list = mk_levels(out, n);
  list_place(gl, sub) = ListSlot{gl, sub, list};
  return list;
}

u32 FK::sub_of(V c) {
  DCHECK(tag(c) == V_CONST);
  if (u32 s = at(c).sub) return s - 1;
  const Decl* d = decl_of(c);
  if (!d) fast_fail("unknown constant");
  if (d->nlp != LP[at(c).b]) fast_fail("incorrect number of universe levels");
  u32 s = mk_sub(d->lps, d->nlp, at(c).b);
  at(c).sub = s + 1;
  return s;
}

// ---------------------------------------------------------------------------
// Which variables a row reads, for those that read one from the 54th on. It
// depends on the file alone, whatever values come and go. But later declarations
// have few of these rows, so the table is emptied before it gets large.

// HI_MORE can persist even after all variables have been bound. To find
// that a row is closed, track just the highest loose variable. Computing
// the full set at each binder can take quadratic space.
u32 FK::frame_width(u32 row) {
  const Row& n = G.nodes[row];
  if (!(n.hi & HI_MORE)) {
    const u64 m = reads(row);
    return m ? 64 - __builtin_clzll(m) : 0;
  }
  if (u32* w = widths.find(row)) return *w;
  FK_CHECK_STACK();
  u32 width = 0;
  auto part = [&](u32 child, u32 under) {
    u32 w = frame_width(child);
    if (w > under && w - under > width) width = w - under;
  };
  switch (node_tag(n.w)) {
    case T_BVAR: width = n.a == NONE ? NONE : n.a + 1; break;
    case T_APP: part(n.a, 0); part(n.b, 0); break;
    case T_LAM: case T_PI: part(n.a, 0); part(n.b, 1); break;
    case T_LET: {
      // The type and value are outside the binder, its body is under
      // it. Retain a memoized width at least every 64 binders.
      u32 r = row, depth = 0;
      do {
        const Row& x = G.nodes[r];
        part(x.a, depth);
        part(x.b, depth);
        r = x.c;
        depth++;
      } while (depth < 64 && node_tag(G.nodes[r].w) == T_LET && (G.nodes[r].hi & HI_MORE));
      part(r, depth);
      break;
    }
    case T_PROJ: part(n.c, 0); break;
    case T_MDATA: part(n.a, 0); break;
    default: fast_fail("unexpected wide row");
  }
  widths.put(row, width);
  return width;
}

// Sixteen rows that follow each other are asked for together, and have their
// places side by side.
static FORCE_INLINE u32 wide_place(u32 row, u32 mask) {
  const u32 r = row / row_at(1);
  return (((r >> 4) * 0x9E3779B1u >> 7 << 4) | (r & 15u)) & mask;
}
FORCE_INLINE FK::RdSlot* FK::find_wide(u32 row) const {
  for (u32 i = wide_place(row, rd_mask); rds[i].row != NONE; i = (i + 1) & rd_mask)
    if (rds[i].row == row) return &rds[i];
  return nullptr;
}
void FK::forget_reads() {
  if (rd_mask >= 4 * RD_MOST) {   // a declaration had very many of its own
    rd_mask = 4 * RD_MOST - 1;
    xfree(rds);
    rds = (RdSlot*)xmalloc(((size_t)rd_mask + 1) * sizeof(RdSlot));
  }
  memset((void*)rds, 0xFF, ((size_t)rd_mask + 1) * sizeof(RdSlot));
  rd_count = 0;
  fars.clear();
}
const FK::RdSlot* FK::put_wide(const RdSlot& s) {
  if (RdSlot* const had = find_wide(s.row)) {
    *had = s;
    return had;
  }
  if ((u64)(rd_count + 1) * 2 > rd_mask) {
    RdSlot* old = rds;
    const u32 cap = rd_mask + 1;
    rd_mask = cap * 2 - 1;
    rds = (RdSlot*)xmalloc((size_t)cap * 2 * sizeof(RdSlot));
    memset((void*)rds, 0xFF, (size_t)cap * 2 * sizeof(RdSlot));
    for (u32 j = 0; j < cap; j++) {
      if (old[j].row == NONE) continue;
      u32 k = wide_place(old[j].row, rd_mask);
      while (rds[k].row != NONE) k = (k + 1) & rd_mask;
      rds[k] = old[j];
    }
    xfree(old);
  }
  u32 i = wide_place(s.row, rd_mask);
  while (rds[i].row != NONE) i = (i + 1) & rd_mask;
  rds[i] = s;
  rd_count++;
  return &rds[i];
}

u64 FK::reads_far(u32 row) {
  const RdSlot* const s = wide_masks(row);
  if (LIKELY(s->far != NONE)) return s->m[0];
  if (!frame_width(row)) return 0;
  return wide_reads(row)->m[0];
}

// The variables of a set, seen from outside a binder.
static FORCE_INLINE void leave_binder(u64* m, u32 n) {
  for (u32 i = 0; i < n; i++) m[i] = m[i] >> 1 | (i + 1 < n ? (m[i + 1] & 1) << 62 : 0);
}
// Each mask says if there is something further on.
static FORCE_INLINE void link_masks(u64* m, u32 n) {
  for (u32 i = n - 1; i > 0; i--)
    if (m[i]) m[i - 1] |= 1ull << 63;
}

// For a row with HI_MORE. The masks take the same room however much it reads,
// so they are made for every such row, as far as they suffice.
const FK::RdSlot* FK::wide_masks(u32 row) {
  if (const RdSlot* const s = find_wide(row)) return s;
  FK_CHECK_STACK();
  RdSlot s{{}, row, 0};
  bool known = rd_depth < 1000;   // a very deep term is for the others, which take less of the stack
  // What a part reads, seen from outside `under` binders (0 or 1).
  auto add = [&](u32 r, u32 under) {
    if (!known) return;
    const Row& n = G.nodes[r];
    u64 x = node_sup(n.w);
    if (x & SUP_OVF) {
      if (UNLIKELY(n.hi & HI_MORE)) {
        const RdSlot* const p = wide_masks(r);
        known = p->far != NONE && !(p->m[RD_MASKS - 1] & RD_MORE);
        u64 m[RD_MASKS];
        for (u32 i = 0; i < RD_MASKS; i++) m[i] = p->m[i] & ~RD_MORE;
        if (under) leave_binder(m, RD_MASKS);
        for (u32 i = 0; i < RD_MASKS; i++) s.m[i] |= m[i];
        return;
      }
      x = (x & (SUP_OVF - 1)) | (u64)n.hi << SUP_BITS;
    }
    s.m[0] |= x >> under;
  };
  rd_depth++;
  const Row& n = G.nodes[row];
  switch (known ? node_tag(n.w) : (u32)T_SORT) {
    case T_BVAR:
      known = n.a < RD_LISTED;
      if (known) s.m[n.a / 63] = 1ull << n.a % 63;
      break;
    case T_APP: add(n.a, 0); add(n.b, 0); break;
    case T_LAM: case T_PI: add(n.a, 0); add(n.b, 1); break;
    case T_LET: add(n.a, 0); add(n.b, 0); add(n.c, 1); break;
    case T_PROJ: add(n.c, 0); break;
    case T_MDATA: add(n.a, 0); break;
    default: break;
  }
  rd_depth--;
  if (!known) s.far = NONE;
  link_masks(s.m, RD_MASKS);
  return put_wide(s);
}

// The same, whatever it reads.
const FK::RdSlot* FK::wide_reads(u32 row) {
  if (const RdSlot* const s = find_wide(row))
    if (LIKELY(s->far != NONE)) return s;
  FK_CHECK_STACK();
  // This row's listed ones are on far_stk from `base` on.
  RdSlot s{{}, row, 0};
  const u32 base = far_stk.n;
  auto add = [&](u32 r, u32 under) {
    const Row& n = G.nodes[r];
    u64 x = node_sup(n.w);
    if (x & SUP_OVF) x = (x & (SUP_OVF - 1)) | (u64)n.hi << SUP_BITS;
    if (!(n.hi & HI_MORE)) {
      s.m[0] |= x >> under;
      return;
    }
    RdSlot p = *wide_reads(r);
    const u32* const far = far_list(p);
    Vec<u32>& part = far_part;
    part.clear();
    part.append(far + 1, far[0]);
    for (u64& m : p.m) m &= ~RD_MORE;
    if (under) {
      leave_binder(p.m, RD_MASKS);
      u32 k = 0;
      for (u32 j = 0; j < part.n; j++) {
        if (part[j] == RD_LISTED) p.m[RD_MASKS - 1] |= 1ull << 62;
        else part[k++] = part[j] - 1;
      }
      part.n = k;
    }
    for (u32 i = 0; i < RD_MASKS; i++) s.m[i] |= p.m[i];
    if (!part.n) return;
    Vec<u32>& both = far_both;
    both.clear();
    u32 a = base, b = 0;
    while (a < far_stk.n || b < part.n) {
      u32 v = b >= part.n || (a < far_stk.n && far_stk[a] <= part[b]) ? far_stk[a] : part[b];
      if (a < far_stk.n && far_stk[a] == v) a++;
      if (b < part.n && part[b] == v) b++;
      both.push(v);
    }
    far_stk.n = base;
    far_stk.append(both.d, both.n);
  };
  // Not a copy of the whole row: while a file is read, links are written into
  // `rep` and into an application's `c`.
  const Row& n = G.nodes[row];
  switch (node_tag(n.w)) {
    case T_BVAR:
      if (n.a < RD_LISTED) s.m[n.a / 63] = 1ull << n.a % 63;
      else far_stk.push(n.a);
      break;
    case T_APP: add(n.a, 0); add(n.b, 0); break;
    case T_LAM: case T_PI: add(n.a, 0); add(n.b, 1); break;
    case T_LET: add(n.a, 0); add(n.b, 0); add(n.c, 1); break;
    case T_PROJ: add(n.c, 0); break;
    case T_MDATA: add(n.a, 0); break;
    default: break;
  }
  if (const u32 many = far_stk.n - base) {
    s.m[RD_MASKS - 1] |= RD_MORE;
    s.far = fars.n;
    fars.push(many);
    fars.append(far_stk.d + base, many);
    far_stk.n = base;
  }
  link_masks(s.m, RD_MASKS);
  return put_wide(s);
}

// ---------------------------------------------------------------------------
// Frames.

// Where frames are written in blocks, a short one is copied in any case: what is
// put in front of it would lie in a block with its own first cells, which are read
// again soon. And a frame has whole blocks for itself, for the same reason.
static FORCE_INLINE u32 frame_room(u32 n) {
  return vec::IN_BLOCKS ? ((n ? n : 1) + vec::BLOCK - 1) & ~(vec::BLOCK - 1) : n;
}
V* FK::grow_frame(const V* top, u64 cx, u32 more) {
  const u32 n = (u32)(cx >> 32);
  if (top == fsp && (!vec::IN_BLOCKS || n > vec::BLOCK)) {
    need_cells(more);
    fsp -= more;
    return (V*)top;
  }
  const u32 room = frame_room(n);
  need_cells((u64)room + more);
  V* t = fsp - room;
  vec::copy_run(top, n, t);
  fsp = t - more;
  return t;
}

V* FK::open_frame(V v, u32 more, u64* cx) {
  const Val& n = at(v);
  const u32 row = n.a;
  const V* c = rest(v);
  u64 m = reads(row);
#if VEC_WIDE
  // Nearly all closures have at most seven values, of the first sixteen variables.
  if (LIKELY(!(m >> 16 | vec::count(m) >> 3))) {
    need_cells((u64)vec::BLOCK + SPARE + more);
    V* const t = fsp - vec::BLOCK;
    const __m256i c8 = _mm256_alignr_epi32(_mm256_setzero_si256(), vec::four_words((const char*)&n.a), 1);
    _mm512_storeu_si512(t, vec::unpack((u32)m, _mm512_zextsi256_si512(c8)));
    const u32 width = m ? 64 - (u32)__builtin_clzll(m) : 0;
#ifdef PLU_DEBUG
    for (u32 i = 0; i < width; i++)
      if (!(m >> i & 1u)) t[i] = PH;
#endif
    fsp = t - more;
    *cx = (u64)width << 32 | n.w >> VSUB_SHIFT;
    return t;
  }
#endif
  u32 width, room;
  const RdSlot* wide = nullptr;
  const u32* far = nullptr;
  if (LIKELY(!(m & RD_MORE))) {
    width = m ? 64 - (u32)__builtin_clzll(m) : 0;
    room = (width + vec::BLOCK - 1) & ~(vec::BLOCK - 1);
  } else {
    m &= ~RD_MORE;
    wide = wide_reads(row);
    far = far_list(*wide);
    u32 last = RD_MASKS - 1;
    while (!(wide->m[last] & ~RD_MORE) && last) last--;
    width = far[0] ? far[far[0]] + 1 : 63 * last + 64 - (u32)__builtin_clzll(wide->m[last]);
    room = (width + 2 * vec::BLOCK) & ~7u;   // a mask is spread from its first variable on, by the block
  }
  need_cells((u64)room + SPARE + more);
  V* t = fsp - room;
  c += vec::spread(m, c, t);
  if (UNLIKELY(wide != nullptr))
    for (u32 i = 1; i < RD_MASKS; i++) c += vec::spread(wide->m[i] & ~RD_MORE, c, t + 63 * i);
#ifdef PLU_DEBUG
  for (u32 i = 0; i < width; i++)
    if (i >= RD_LISTED || !((wide ? wide->m[i / 63] : m) >> i % 63 & 1u)) t[i] = PH;
#endif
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
  const u64 before = left_out;
  V v = eval_miss(row, no_frame(), sub);
  shut_take(row, sub).val = v | mark<VALUE>(before);
  return v;
}

V FK::eval_open(size_t row, const V* top, u64 cx) {
  const u32 t = G.nodes[row].w & 15u;
  if (t == T_LAM || t == T_PI) return mk_closure(t == T_LAM ? V_LAM : V_PI, row, top, cx);
  return cached_value(row, top, cx);
}

NOINLINE V FK::value(u32 row, const V* top, u64 cx) {
  return eval(row, top, cx);
}

template <> V FK::miss<FK::VALUE>(u32 row, const V* top, u64 cx) { return eval_miss(row, top, cx); }

V FK::eval_miss(u32 row, const V* top, u64 cx) {
  FK_CHECK_STACK();
  COUNT(st.evals);
  COUNT(st.why.evals[st.why.now]);
  COUNT(st.why.proofs[st.why.in_proof ? st.why.now : PURPOSES]);
  steps++;
  const Row& n = G.nodes[row];
  switch (n.w & 15u) {
    case T_APP: return eval_app_long(row, top, cx);   // seldom here
    case T_SORT: return mk_sort(lvl(n.a, (u32)cx));
    case T_CONST: return eval_const(row, n, cx);
    case T_LAM: return mk_lam(row, top, cx);
    case T_PI: return mk_closure(V_PI, row, top, cx);
    case T_LET: return eval_let(row, top, cx);
    case T_PROJ: return mk_proj(n.a, n.b, value(n.c, top, cx));
    case T_NAT:
      if (n.w & F_X) return mk_nat_bn((const BN*)node_ptr(n));
      return mk_nat(node_u64(n));
    case T_STR: return mk_lit(V_STR, (const Str*)node_ptr(n));
    case T_BYTES: return mk_lit(V_BYTES, (const Str*)node_ptr(n));
    case T_MDATA: return value(n.a, top, cx);
    default: fast_fail("unexpected row");
  }
}

#ifdef PLU_COUNT
// Which arguments of the application are proofs. Bit i: the i-th from the end.
static u64 proofs_from_the_end(u32 row, FK& k) {
  u32 n = 0, fn = row;
  for (; node_tag(G.nodes[fn].w) == T_APP; fn = G.nodes[fn].a) n++;
  if (node_tag(G.nodes[fn].w) != T_CONST) return 0;
  const Decl* const d = k.find(G.nodes[fn].a);
  if (!d) return 0;
  const u64 from_front = proof_binders(d);
  u64 r = 0;
  u32 i = 0;
  for (u32 a = row; a != fn; a = G.nodes[a].a, i++)
    if (i < 64 && n - 1 - i < 63 && (from_front >> (n - 1 - i) & 1u) && node_tag(G.nodes[G.nodes[a].b].w) != T_BVAR) r |= 1ull << i;
  return r;
}
#define ARG_OF(x, i) ([&] { const For for_(st.why, (i) < 64 && (proofs >> ((i) & 63) & 1u)); return eval_arg(x, top, cx); }())
#define OLD_OR_NEW(...) ([&] { const u64 made = tier[0].made + tier[1].made; const V r_ = __VA_ARGS__; st.why.old[st.why.now] += tier[0].made + tier[1].made == made; return r_; }())
#else
#define ARG_OF(x, i) eval_arg(x, top, cx)
#define OLD_OR_NEW(...) __VA_ARGS__
#endif

FORCE_INLINE V FK::eval_app(size_t row, const V* top, u64 cx) {
#ifdef PLU_COUNT
  const u64 proofs = proofs_from_the_end((u32)row, *this);
#endif
  // Two to a word, as the record has them: the head, which is found last, with
  // the last argument, then the others from the back.
  u64 q[(APP_INLINE + SPARE) / 2 + 1];
#if !VEC_WIDE
  q[1] = q[2] = q[3] = 0;
#endif
  u64 half = 0;
  u32 n = 0;
  size_t fn;
  V newest = 0;
  const Row* x = &G.nodes[row];
  for (;;) {
    const V a = ARG_OF(*x, n);
    q[n >> 1] = half | (u64)a << 32;
    newest = a > newest ? a : newest;
    n++;
    fn = x->a;
    x = &G.nodes[fn];
    if ((x->w & 15u) != T_APP) break;
    const V b = ARG_OF(*x, n);
    half = b;
    newest = b > newest ? b : newest;
    n++;
    fn = x->a;
    x = &G.nodes[fn];
    if ((x->w & 15u) != T_APP) {
      q[n >> 1] = half;
      break;
    }
    if (UNLIKELY(n >= APP_INLINE)) return eval_app_long(row, top, cx);
  }
  V h;
  u32 hw;   // the first word of its record, or only the flags if it is a constant
  if (LIKELY((x->w & 15u) == T_CONST)) {
    const u64 key = under(fn, if_flag(x->w, F_LPARAM, (u32)cx));
    const NamedSlot& s = named_place(key);
    if (LIKELY(s.key == key)) {
      h = s.val & ID_MASK;
      hw = s.val >> HEAD_SHIFT & VF_HEAD;
      DCHECK(tag(h) == V_CONST && (at(h).w & VF_HEAD) == hw);
    } else {
      h = eval_const_miss((u32)fn, (u32)key);
      hw = at(h).w;
    }
  } else {
    DCHECK((x->w & 15u) != T_BVAR || (x->a < (cx >> 32) && top[x->a] > PH));
    h = (x->w & 15u) == T_BVAR ? top[x->a] : value((u32)fn, top, cx);
    hw = at(h).w;
  }
  const bool joins = (hw & 15u) == V_APP || (hw & 15u) == V_LAM;
#if VEC_WIDE
  if (UNLIKELY(n > 15)) return mk_app(h, (const V*)q + 1, n);
  q[0] |= h;
  __m512i r = _mm512_zextsi256_si512(vec::four_words((const char*)q));
  if (UNLIKELY(n > 7)) r = _mm512_inserti64x4(r, vec::four_words((const char*)(q + 4)), 1);
  r = _mm512_maskz_mov_epi32(vec::first_cells(n + 1), r);
  if (UNLIKELY(joins)) {
    _mm512_storeu_si512(q, vec::behind_first(r));
    return mk_app(h, (const V*)q, n);
  }
  newest = h > newest ? h : newest;
  return OLD_OR_NEW(intern_cells(V_APP | (hw & VF_HEAD) | n << VSUB_SHIFT, r, n + 1, newest));
#else
  if (UNLIKELY(joins)) return mk_app(h, (const V*)q + 1, n);
  q[0] |= h;
  newest = h > newest ? h : newest;
  return OLD_OR_NEW(intern_here(V_APP | (hw & VF_HEAD) | n << VSUB_SHIFT, q, (n + 2) / 2, newest));
#endif
}

#ifdef PLU_DEBUG
bool FK::is_entry(const Loose& e, u32 row, const V* top, u64 cx) {
  const Row& n = G.nodes[row];
  return vec::is_key(e.key, vec::far_key(reads(row), top, first_copy(row, n), (u32)cx));
}
#endif

// An open row whose value is not known is nearly always an application. Its
// entry has the key already. What is evaluated on the way may take the entry
// for itself, and then has put a value there: evaluation asks for no types.
NOINLINE V FK::value_miss(u32 row, const V* top, u64 cx, Loose* e) {
  const u64 before = left_out;
  V v;
  if (LIKELY(row_tag(row) == T_APP)) {
    FK_CHECK_STACK();
    COUNT(st.evals);
    COUNT(st.why.evals[st.why.now]);
    COUNT(st.why.proofs[st.why.in_proof ? st.why.now : PURPOSES]);
    steps++;
    v = eval_app(row, top, cx);
  } else {
    v = eval_miss(row, top, cx);
  }
  if (LIKELY(!e->val)) {
    DCHECK(is_entry(*e, row, top, cx));
    put_val(e, v | mark<VALUE>(before));
  }
  return v;
}

// Is v the value of the row, an open application? To see that, the row and that
// value are gone through side by side. It takes no hashing, and makes no values.
// "No" may also mean that it would take long to tell.
NOINLINE bool FK::app_is(u32 row, const V* top, u64 cx, V v) {
  if (tag(v) != V_APP || !matches_left) return false;
  matches_left--;
  const V* as = rest(v);      // last first, as the rows are
  const V* const end = as + nargs(v);
  const Row* n = &G.nodes[row];
  auto is = [&](u32 part, V p) {
    const Row& m = G.nodes[part];
    if ((m.w & 15u) == T_BVAR) return top[m.a] == p;
    if ((m.w & 15u) == T_APP && m.w >= (1u << SUP_SHIFT)) return app_is(part, top, cx, p);
    return eval(part, top, cx) == p;
  };
  do {
    if (as == end || !is(n->b, *as)) return false;
    as++;
    row = n->a;
    n = &G.nodes[row];
  } while ((n->w & 15u) == T_APP);
  // The head of an application's value is neither one itself nor a function. So
  // with the same head the row's value has nothing joined to it or reduced.
  DCHECK(tag(at(v).a) != V_APP && tag(at(v).a) != V_LAM);
  return as == end && is(row, at(v).a);
}
// The same as value_miss where the value is probably v, which is there already.
NOINLINE V FK::value_miss_as(u32 row, const V* top, u64 cx, Loose* e, V v) {
  const u64 before = left_out;
  matches_left = MATCHES;
  if (row_tag(row) == T_APP && app_is(row, top, cx, v)) {
    if (LIKELY(!e->val)) put_val(e, v | mark<VALUE>(before));
    return v;
  }
  return value_miss(row, top, cx, e);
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
  for (u32 r = row; r != fn; r = G.nodes[r].a) as[i++] = value(G.nodes[r].b, top, cx);
  V v = mk_app(value(fn, top, cx), as, n);
  fsp = save;
  return v;
}

V FK::eval_let(u32 row, const V* top, u64 cx) {
  left_out++;
  u32 depth = 0;
  for (u32 r = row; node_tag(G.nodes[r].w) == T_LET; r = G.nodes[r].c) depth++;
  V* const save = fsp;
  V* t = grow_frame(top, cx, depth);
  u32 previous = NONE;
  do {
    const Row& n = G.nodes[row];
    V x = PH;
    if (reads0(n.c)) {
      // A repeated application on the preceding value usually gets a
      // different argument at every step. Keep the value in the frame.
      if (n.b == previous && node_sup(G.nodes[n.b].w) == 1 && node_tag(G.nodes[n.b].w) == T_APP)
        x = eval_miss(n.b, t, cx);
      else x = value(n.b, t, cx);
    }
    previous = n.b;
    t = vec::put_front(t, x);
    cx += CELL;
    row = n.c;
  } while (node_tag(G.nodes[row].w) == T_LET);
  V v = value(row, t, cx);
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
  V* const save = fsp;
  const V r = eval(row, args_frame(as + (n - k), k), (u64)k << 32 | sub);
  fsp = save;
  return r;
}

V FK::dom_miss(V b) {
  V* const save = fsp;
  u64 cx;
  V* t = open_frame(b, 0, &cx);
  V d = AS(FOR_OPEN, value(G.nodes[at(b).a].a, t, cx));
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
  V* const t = vec::put_front(open_frame(b, 1, &cx), r0 ? x : PH);
  cx += CELL;
  V r = AS(FOR_OPEN, tag(b) == V_PILAM ? typed<false>(body, t, cx) : value(body, t, cx));
  fsp = save;
  if (!r0) at(b).cod = keep(b, r);
  return r;
}

// ---------------------------------------------------------------------------
// Sessions.

void FK::large_pages() {
  modest = false;
  want_large_pages(mem, VALUE_BYTES);
  want_large_pages(near_lines, LINE_BYTES);
  for (Tier& T : tier) want_large_pages(T.blocks, BLOCK_BYTES);
}

void FK::stores(std::vector<Range>& all) const {
  all.push_back(Range{mem, VALUE_BYTES});
  all.push_back(Range{near_lines, LINE_BYTES});
  for (const Tier& T : tier) all.push_back(Range{T.blocks, BLOCK_BYTES});
  all.push_back(Range{fbase, (size_t)(fend - fbase) * sizeof(V)});
}

#ifndef PLU_WIDE
FastKernel* make_fast_kernel(u32 thread) {
  FastKernel* const wide = make_wide_kernel(thread);
  return wide ? wide : new FK();
}
#endif

void FK::init() {
  stack_limit = g_stack_limit;
  names.arena = &arena;
  L.init(&names);
  // From the start of a large page on, with one more behind. In a small file the
  // stores begin a little before the end of a first one, which is not asked for:
  // to clear large pages would take longer than all the rest.
  modest = G.nnodes < (1u << 16);
  const size_t LARGE = (size_t)2 << 20;
  mem = (char*)reserve_pages(VALUE_BYTES + 2 * LARGE, false);
  mem = (char*)(((uintptr_t)mem + LARGE - 1) & ~(uintptr_t)(LARGE - 1));
  near_lines = (NearLine*)reserve_pages(LINE_BYTES, false);
  for (Tier& T : tier) T.blocks = (NearLine*)reserve_pages(BLOCK_BYTES, false);
  const u32 skip = modest ? LARGE_UNITS - (1u << 13) : 0;
  tier[0].first = skip ? skip : 8;   // below: "none" and the placeholder
  tier[0].end = OPEN;
  tier[1].first = OPEN + skip;
  tier[1].end = 1u << ID_BITS;
  if (!modest) large_pages();
  // Tables as large as the export gives reason to: clearing them is what
  // takes longest in a small file. See full_caches. An open value comes to the
  // table only if no block has room for it.
  u32 k = 6;
  while (k < 24 && G.nnodes >> k) k++;
  tier[0].base_bits = k + 1 < 16 ? k + 1 : 16;
  tier[1].base_bits = k + 1 < 10 ? k + 1 : 10;
  for (Tier& T : tier) {
    tab_init(T, T.base_bits);
    T.n = T.lim = T.first;
  }
  at(PH).w = V_PH;
  const size_t cells = (size_t)1 << 26;
  fbase = (V*)reserve_pages(cells * sizeof(V), !modest);
  fend = fbase + cells - 2 * SPARE;
  fsp = fend;
  // The level, substitution and read-set tables also grow on demand.
  // Avoid clearing three full tables on a file with only a few rows.
  const u32 cap = 1u << (k < 12 ? k : 12);
  lt.init(cap);
  subt.init(cap);
  bigt.init(1u << 8);
  strt.init(1u << 8);
  rd_mask = cap - 1;
  rds = (RdSlot*)xmalloc(((size_t)rd_mask + 1) * sizeof(RdSlot));
  memset((void*)rds, 0xFF, ((size_t)rd_mask + 1) * sizeof(RdSlot));
  if (const char* s = getenv("PLU_PB")) {   // tuning: START,SHORT,EARN16
    unsigned long long x, y, z;
    if (sscanf(s, "%llu,%llu,%llu", &x, &y, &z) == 3) probe.START = x, probe.SHORT = y, probe.EARN16 = z;
  }
  // testing: small caches forget more, which must not change any answer
  if (const char* s = getenv("PLU_EVC")) {   // in the order of Places, or one number for all
    u32* const p[] = {&full.shut, &full.loose, &full.level, &full.list, &full.constant, &full.equal};
    unsigned x[6];
    const int k = sscanf(s, "%u,%u,%u,%u,%u,%u", x, x + 1, x + 2, x + 3, x + 4, x + 5);
    for (int i = 0; i < 6 && k >= 1; i++) {
      if (i >= k && k > 1) break;
      const u32 y = x[k == 1 ? 0 : i];
      *p[i] = y < 1 ? 1 : y > 24 ? 24 : y;
    }
  }
  shut = (Shut*)reserve_pages(sizeof(Shut) << full.shut);
  loose = (Loose*)reserve_pages(sizeof(Loose) << full.loose);
  lvc = (LvSlot*)reserve_pages(sizeof(LvSlot) << full.level);
  llc = (ListSlot*)reserve_pages(sizeof(ListSlot) << full.list);
  named = (NamedSlot*)reserve_pages(sizeof(NamedSlot) << full.constant);
  cvc = (ConstSlot*)reserve_pages(sizeof(ConstSlot) << full.constant);
  eq_last = (u64*)reserve_pages(sizeof(u64) << full.equal);
  field_rows = (FieldRow*)reserve_pages(sizeof(FieldRow) * FIELD_ROWS);
  tell_area("closed-values", mem, (size_t)OPEN * 8);
  tell_area("open-values", mem + (size_t)OPEN * 8, VALUE_BYTES - (size_t)OPEN * 8);
  tell_area("closed-lines", near_lines, sizeof(NearLine) * (OPEN >> LINE_SHIFT));
  tell_area("open-lines", near_lines + (OPEN >> LINE_SHIFT), LINE_BYTES - sizeof(NearLine) * (OPEN >> LINE_SHIFT));
  for (const Tier& T : tier) tell_area("blocks", T.blocks, BLOCK_BYTES);
  tell_area("frames", fbase, cells * sizeof(V));
  tell_area("shut", shut, sizeof(Shut) << full.shut);
  tell_area("loose", loose, sizeof(Loose) << full.loose);
  tell_area("levels-cache", lvc, sizeof(LvSlot) << full.level);
  tell_area("lists-cache", llc, sizeof(ListSlot) << full.list);
  tell_area("named", named, sizeof(NamedSlot) << full.constant);
  tell_area("constants-cache", cvc, sizeof(ConstSlot) << full.constant);
  tell_area("equal", eq_last, sizeof(u64) << full.equal);
  set_places(k);
  closed_limit = 3u << 20;      // 24 MB
  open_limit = 3u << 18;        // 6 MB
  large = 1u << 23;             // 64 MB
  if (const char* s = getenv("PLU_VALUES")) {   // in units of 8 bytes: closed,open,large
    unsigned x, y, z;
    int k = sscanf(s, "%u,%u,%u", &x, &y, &z);
    if (k >= 1) closed_limit = x;
    if (k >= 1) open_limit = k >= 2 ? y : x;
    if (k >= 3) large = z;
  }
  // testing: how many units a store may hold. They are the last ones it can
  // have, so that what happens at its very end happens in small files too.
  if (const char* s = getenv("PLU_VALUE_CAP")) {
    const u32 cap = (u32)strtoul(s, nullptr, 10);
    for (Tier& T : tier)
      if (cap < T.end - T.first) T.n = T.lim = T.first = T.end - cap;
  }
  step_limit = ~0ull;
  if (const char* s = getenv("PLU_STEPS")) step_limit = strtoull(s, nullptr, 10);
  reset_session();
}

void FK::start_over() {
  stack_limit = g_stack_limit;
  hidden_at = hidden_n = 0;
  reset_session();
}

// Drop the values that mention a local, and all that names one.
// A small file with much to compute gets the full caches when a store of
// values has to grow. Their memory is there from the start, since a lookup may
// be going on: it writes its result to the old place, where nobody finds it.
void FK::full_caches() {
  const Places had = drop;
  set_places(64);
  if (memcmp(&had, &drop, sizeof drop) == 0) return;
  clear_open_caches();
  clear_closed_caches();
}
// As many places as the full caches have, but at most two to the power of `most`.
void FK::set_places(u32 most) {
  auto bits = [&](u32 all) { return 64 - (all < most ? all : most); };
  drop = Places{bits(full.shut), bits(full.loose), bits(full.level), bits(full.list), bits(full.constant), bits(full.equal)};
  loose_mask = (u32)(((sizeof(Loose) << (64 - drop.loose)) - 1) & ~(sizeof(Loose) - 1));
}
void FK::clear_open_caches() {
  memset((void*)eq_last, 0, sizeof(u64) << (64 - drop.equal));
  memset((void*)loose, 0xFF, sizeof(Loose) << (64 - drop.loose));
}
void FK::clear_closed_caches() {
  memset((void*)shut, 0xFF, sizeof(Shut) << (64 - drop.shut));
  memset((void*)lvc, 0, sizeof(LvSlot) << (64 - drop.level));
  memset((void*)llc, 0, sizeof(ListSlot) << (64 - drop.list));
  memset((void*)named, 0xFF, sizeof(NamedSlot) << (64 - drop.constant));
  memset((void*)cvc, 0xFF, sizeof(ConstSlot) << (64 - drop.constant));
}

void FK::reset_open() {
  wide_seen.clear();
  const double begun = UNLIKELY(nlimits) ? now_seconds() : 0;
  sized_list = 0;
  Tier& T = tier[1];
  st.open_resets++;
  st.values += T.made;
  st.opens += T.made;
  st.units += T.used();
  clear_tier(T);
  clear_open_caches();
  eq_yes[1].clear();
  unit_like[1].clear();
  eq_no.clear();
  eq_out.clear();
  open_ty.clear();
  lcount.clear();
  if (UNLIKELY(nlimits)) {
    // Each size is to hold as much as the others over the whole run. So a store of
    // half the size has its turn twice as often.
    emptied++;
    limit_lot = limit_lot * 6364136223846793005ull + 1442695040888963407ull;
    u32 all = 0;
    for (u32 i = 0; i < nlimits; i++) all += limit[0] / limit[i];
    u32 x = (u32)(limit_lot >> 40) % all;
    limit_before = limit_now;
    limit_now = 0;
    while (x >= limit[0] / limit[limit_now]) x -= limit[0] / limit[limit_now++];
    open_limit = limit[limit_now];
    emptying += (u64)((now_seconds() - begun) * 1e9);
  }
}

void FK::reset_session() {
  st.resets++;
  tasks_seen = 0;
  reset_open();
  st.values += tier[0].made;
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
  clear_closed_caches();
  if (field_rows_used) {            // it depends on which constructors are there
    memset((void*)field_rows, 0, sizeof(FieldRow) * FIELD_ROWS);
    field_rows_used = false;
  }
  for (u32 i = 0; i < WKI_COUNT; i++) wkv[i] = 0;
  LP.push(0);                       // the empty level list at offset 0
  subs.push(Sub{nullptr, 0, 0});
  // The parameters every declaration's own are renamed to: names of the
  // worker's own that no file can spell.
  canon.clear();
  u32 pre = names.priv("universe");
  for (u32 i = 0; i < 64; i++) canon.push(L.param(names.num(pre, i)));
  eager_reduce = false;
}
