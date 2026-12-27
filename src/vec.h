// Words by the eight: collecting the values that a mask selects, spreading them
// again, and comparing and hashing what was collected. With AVX2 on x86-64, with
// NEON and AES on arm64 where the compiler has its header, and in plain C++
// elsewhere. All three give the same results but for the hash.
//
// Who passes values to be collected or spread sees to it that eight words more
// than there are may be read.
#pragma once
#include "base.h"

// No AES on x86-64: compilers that build for Haswell do not take it for granted.
#if defined(__AVX2__) && defined(__SSE4_2__)
#define VEC_AVX2 1
#include <immintrin.h>
#elif defined(__aarch64__) && defined(__ARM_FEATURE_AES) && defined(__ARM_FEATURE_CRC32)
#if __has_include(<arm_neon.h>)
#define VEC_NEON 1
#include <arm_acle.h>
#include <arm_neon.h>
#endif
#endif

namespace vec {

// For a mask of eight: which word comes k-th (0x80: none), and as which of the
// collected ones word i comes.
struct Order { u8 v[256][8]; };
constexpr Order make_collect() {
  Order t{};
  for (u32 m = 0; m < 256; m++) {
    u32 k = 0;
    for (u32 i = 0; i < 8; i++)
      if ((m >> i) & 1u) t.v[m][k++] = (u8)i;
    while (k < 8) t.v[m][k++] = 0x80;
  }
  return t;
}
constexpr Order make_spread() {
  Order t{};
  for (u32 m = 0; m < 256; m++) {
    u32 k = 0;
    for (u32 i = 0; i < 8; i++) {
      t.v[m][i] = (u8)(k & 7u);
      if ((m >> i) & 1u) k++;
    }
  }
  return t;
}
alignas(64) inline constexpr Order COLLECT = make_collect();
alignas(64) inline constexpr Order SPREAD = make_spread();

// To put eight words behind k others: where each comes from when all move up by
// k places, the last k to the front; and all bits set in the places from k on.
struct Shift { u32 from[9][8], stay[9][8]; };
constexpr Shift make_shift() {
  Shift t{};
  for (u32 k = 0; k <= 8; k++)
    for (u32 i = 0; i < 8; i++) {
      t.from[k][i] = (i - k) & 7u;
      t.stay[k][i] = i >= k ? ~0u : 0u;
    }
  return t;
}
alignas(64) inline constexpr Shift SHIFT = make_shift();

FORCE_INLINE u32 count(u64 m) { return (u32)__builtin_popcountll(m); }

FORCE_INLINE u64 mum(u64 a, u64 b) {
  u128 r = (u128)a * b;
  return (u64)r ^ (u64)(r >> 64);
}

#if VEC_NEON
// The same orders as the bytes that a table lookup wants.
struct ByteOrder { u8 v[256][32]; };
constexpr ByteOrder to_bytes(const Order& o) {
  ByteOrder t{};
  for (u32 m = 0; m < 256; m++)
    for (u32 i = 0; i < 32; i++) {
      const u8 k = o.v[m][i / 4];
      t.v[m][i] = k & 0x80 ? 0xFF : (u8)(k * 4 + i % 4);
    }
  return t;
}
alignas(64) inline constexpr ByteOrder COLLECT_BYTES = to_bytes(COLLECT);
alignas(64) inline constexpr ByteOrder SPREAD_BYTES = to_bytes(SPREAD);
#endif

// dst[0..8) = the words of src[0..8) that m selects, in order, then zeros.
FORCE_INLINE void collect8(const u32* src, u32 m, u32* dst) {
#if VEC_AVX2
  const __m256i ix = _mm256_cvtepi8_epi32(_mm_loadl_epi64((const __m128i*)COLLECT.v[m]));
  const __m256i x = _mm256_permutevar8x32_epi32(_mm256_loadu_si256((const __m256i*)src), ix);
  _mm256_storeu_si256((__m256i*)dst, _mm256_andnot_si256(_mm256_srai_epi32(ix, 31), x));
#elif VEC_NEON
  const uint8x16x2_t x = vld1q_u8_x2((const u8*)src);
  const u8* o = COLLECT_BYTES.v[m];
  vst1q_u8((u8*)dst, vqtbl2q_u8(x, vld1q_u8(o)));
  vst1q_u8((u8*)dst + 16, vqtbl2q_u8(x, vld1q_u8(o + 16)));
#else
  u32 k = 0;
  for (; m; m &= m - 1) dst[k++] = src[__builtin_ctz(m)];
  while (k < 8) dst[k++] = 0;
#endif
}

// The words of src that m selects go to dst, in order; their number is
// returned. Up to eight words after them are overwritten.
FORCE_INLINE u32 collect(u64 m, const u32* src, u32* dst) {
#if VEC_AVX2 || VEC_NEON
  if (!m) return 0;
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  u32 k = 0;
  for (;;) {
    collect8(src, (u32)m & 255u, dst + k);
    k += count(m & 255u);
    m >>= 8;
    if (LIKELY(!m)) return k;
    src += 8;
  }
#else
  u32 k = 0;
  for (; m; m &= m - 1) dst[k++] = src[__builtin_ctzll(m)];
  return k;
#endif
}

// The way back: the first word of src goes where m has its first bit, and so
// on. dst has room for the bits of m rounded up to a multiple of eight. What
// goes to the other places means nothing. Returns how many words were taken.
FORCE_INLINE u32 spread(u64 m, const u32* src, u32* dst) {
  u32 k = 0;
#if VEC_AVX2
  for (; m; m >>= 8, dst += 8) {
    const __m256i ix = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i*)SPREAD.v[m & 255u]));
    _mm256_storeu_si256((__m256i*)dst,
                        _mm256_permutevar8x32_epi32(_mm256_loadu_si256((const __m256i*)(src + k)), ix));
    k += count(m & 255u);
  }
#elif VEC_NEON
  for (; m; m >>= 8, dst += 8) {
    const uint8x16x2_t x = vld1q_u8_x2((const u8*)(src + k));
    const u8* o = SPREAD_BYTES.v[m & 255u];
    vst1q_u8((u8*)dst, vqtbl2q_u8(x, vld1q_u8(o)));
    vst1q_u8((u8*)dst + 16, vqtbl2q_u8(x, vld1q_u8(o + 16)));
    k += count(m & 255u);
  }
#else
  for (; m; m &= m - 1) dst[__builtin_ctzll(m)] = src[k++];
#endif
  return k;
}

// A hash of w and k words of 8 bytes: `first`, then those at p.
FORCE_INLINE u32 hash_words(u32 w, u64 first, const u32* p, u32 k) {
#if VEC_AVX2
  u64 h = _mm_crc32_u64(w, first);
  if (k > 1) h = _mm_crc32_u64(h, load64(p));   // nearly always two or three words in all
  if (k > 2) h = _mm_crc32_u64(h, load64(p + 2));
  for (u32 i = 3; UNLIKELY(i < k); i++) h = _mm_crc32_u64(h, load64(p + 2 * i - 2));
  return (u32)h * 0x9E3779B1u;
#elif VEC_NEON
  u32 h = __crc32cd(w, first);
  if (k > 1) h = __crc32cd(h, load64(p));
  if (k > 2) h = __crc32cd(h, load64(p + 2));
  for (u32 i = 3; UNLIKELY(i < k); i++) h = __crc32cd(h, load64(p + 2 * i - 2));
  return h * 0x9E3779B1u;
#else
  u64 h = mum(first ^ 0x243F6A8885A308D3ull, (k > 1 ? load64(p) : 0) ^ ((u64)w << 32) ^ 0x13198A2E03707344ull);
  for (u32 i = 1; i + 1 < k; i += 2)
    h = mum(load64(p + 2 * i) ^ h, (i + 2 < k ? load64(p + 2 * i + 2) : 0) ^ 0xA4093822299F31D0ull);
  return (u32)(h >> 32);
#endif
}

// What a cache entry is found by: up to twelve values, then zeros, and two
// words more. An entry has these fourteen words first and two of its own after
// them, 64 bytes in all, and begins at a multiple of 64. A key is two halves
// so that it can be handed on in registers.
//
// Kept: a key that waits while its value is worked out. It has no alignment, for
// FTLC would look for an aligned place on the stack in every call.
struct Kept { u32 w[16]; };
// near: the values are within sixteen places of each other, which needs no
// memory to put them together.
FORCE_INLINE bool near(u64 m) { return !(m >> __builtin_ctzll(m) >> 16); }

#if VEC_AVX2
typedef __m256i Half;
struct Key {
  Half lo, hi;
};
FORCE_INLINE __m256i pick(const u32* src, u32 m) {
  const __m256i ix = _mm256_cvtepi8_epi32(_mm_loadl_epi64((const __m128i*)COLLECT.v[m]));
  const __m256i x = _mm256_permutevar8x32_epi32(_mm256_loadu_si256((const __m256i*)src), ix);
  return _mm256_andnot_si256(_mm256_srai_epi32(ix, 31), x);
}
FORCE_INLINE __m128i own(u32 x, u32 y) { return _mm_cvtsi64_si128((long long)((u64)y << 32 | x)); }
FORCE_INLINE Key near_key(u64 m, const u32* src, u32 x, u32 y) {
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  const __m256i lo = pick(src, (u32)m & 255u);
  const __m128i o = own(x, y);
  // This makes the other half zero by itself. FTLC would keep a zero for it in memory.
  if (LIKELY(!(m >> 8))) return Key{lo, _mm256_permute2x128_si256(_mm256_castsi128_si256(o), _mm256_castsi128_si256(o), 0x08)};
  const u32 k = count(m & 255u);
  const __m256i up = _mm256_permutevar8x32_epi32(pick(src + 8, (u32)(m >> 8)),
                                                 _mm256_load_si256((const __m256i*)SHIFT.from[k]));
  const __m256i stay = _mm256_load_si256((const __m256i*)SHIFT.stay[k]);
  return Key{_mm256_or_si256(lo, _mm256_and_si256(up, stay)), _mm256_inserti128_si256(_mm256_andnot_si256(stay, up), o, 1)};
}
FORCE_INLINE Key far_key(u64 m, const u32* src, u32 x, u32 y) {
  u32 b[24];
  const u32 k = collect(m, src, b);
  for (u32 i = k; i < 12; i++) b[i] = 0;
  b[12] = x;
  b[13] = y;
  b[14] = b[15] = 0;
  return Key{_mm256_loadu_si256((const __m256i*)b), _mm256_loadu_si256((const __m256i*)(b + 8))};
}
// Each word of the first half times the word below it, and the sum of these.
// Values and rows have fewer than 32 bits, so that with the constants no factor
// is 0, which would hide the other. The place is what remains of 64 bits when
// the last `drop` are gone.
FORCE_INLINE u64 place(const Key& k, u32 drop) {
  const __m256i a = _mm256_xor_si256(k.lo, _mm256_setr_epi32((int)0x9E3779B1, (int)0xC2B2AE3D, (int)0xD6E8FEB9, (int)0x85EBCA77,
                                                             (int)0xFF51AFD7, (int)0xC4CEB9FE, (int)0xA0761D65, (int)0xE7037ED1));
  const __m256i b = _mm256_xor_si256(k.hi, _mm256_setr_epi32((int)0x8EBC6AF1, (int)0x9E6C63D1, (int)0xD1B54A33, (int)0xEB44ACCB,
                                                             (int)0xB5297A4D, (int)0x94D049BB, (int)0xBF58476D, (int)0xDB4F0B91));
  const __m256i s = _mm256_add_epi64(_mm256_mul_epu32(a, b), _mm256_mul_epu32(_mm256_srli_epi64(a, 32), _mm256_srli_epi64(b, 32)));
  const __m128i t = _mm_add_epi64(_mm256_castsi256_si128(s), _mm256_extracti128_si256(s, 1));
  const u64 h = (u64)_mm_cvtsi128_si64(_mm_add_epi64(t, _mm_unpackhi_epi64(t, t)));
  return h * 0x9E3779B97F4A7C15ull >> drop;
}
FORCE_INLINE bool is_key(const u32* e, const Key& k) {
  const u32 a = (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi32(_mm256_load_si256((const __m256i*)e), k.lo));
  const u32 b = (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi32(_mm256_load_si256((const __m256i*)(e + 8)), k.hi));
  return (a & (b | 0xFF000000u)) == ~0u;   // the last two words are the entry's own
}
FORCE_INLINE void put_key(u32* e, const Key& k) {   // the entry's own words become 0
  _mm256_store_si256((__m256i*)e, k.lo);
  _mm256_store_si256((__m256i*)(e + 8), k.hi);
}
FORCE_INLINE Kept keep(const Key& k) {
  Kept r;
  _mm256_storeu_si256((__m256i*)r.w, k.lo);
  _mm256_storeu_si256((__m256i*)(r.w + 8), k.hi);
  return r;
}
FORCE_INLINE Key kept(const Kept& k) {
  return Key{_mm256_loadu_si256((const __m256i*)k.w), _mm256_loadu_si256((const __m256i*)(k.w + 8))};
}
#elif VEC_NEON
typedef uint8x16x2_t Half;
struct Key {
  Half lo, hi;
};
// The same as bytes, for a lookup in two vectors: 0xFF gives 0.
struct ByteShift { u8 stay[9][32], over[9][16]; };
constexpr ByteShift make_byte_shift() {
  ByteShift t{};
  for (u32 k = 0; k <= 8; k++) {
    for (u32 i = 0; i < 32; i++) t.stay[k][i] = i >= 4 * k ? (u8)(i - 4 * k) : 0xFF;
    for (u32 i = 0; i < 16; i++) t.over[k][i] = 32 + i - 4 * k < 32 ? (u8)(32 + i - 4 * k) : 0xFF;
  }
  return t;
}
alignas(64) inline constexpr ByteShift BYTE_SHIFT = make_byte_shift();
FORCE_INLINE uint8x16x2_t pick(const u32* src, u32 m) {
  const uint8x16x2_t v = vld1q_u8_x2((const u8*)src);
  const u8* o = COLLECT_BYTES.v[m];
  return uint8x16x2_t{{vqtbl2q_u8(v, vld1q_u8(o)), vqtbl2q_u8(v, vld1q_u8(o + 16))}};
}
FORCE_INLINE uint8x16_t last(u32 x, u32 y) {
  return vreinterpretq_u8_u64(vcombine_u64(vcreate_u64((u64)y << 32 | x), vcreate_u64(0)));
}
FORCE_INLINE Key near_key(u64 m, const u32* src, u32 x, u32 y) {
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  Key r;
  r.lo = pick(src, (u32)m & 255u);
  r.hi.val[0] = vdupq_n_u8(0);
  if (m >> 8) {
    const u32 k = count(m & 255u);
    const uint8x16x2_t up = pick(src + 8, (u32)(m >> 8));
    const u8* s = BYTE_SHIFT.stay[k];
    r.lo.val[0] = vorrq_u8(r.lo.val[0], vqtbl2q_u8(up, vld1q_u8(s)));
    r.lo.val[1] = vorrq_u8(r.lo.val[1], vqtbl2q_u8(up, vld1q_u8(s + 16)));
    r.hi.val[0] = vqtbl2q_u8(up, vld1q_u8(BYTE_SHIFT.over[k]));
  }
  r.hi.val[1] = last(x, y);
  return r;
}
FORCE_INLINE Key far_key(u64 m, const u32* src, u32 x, u32 y) {
  alignas(16) u32 b[24] = {0};
  const u32 k = collect(m, src, b);
  for (u32 i = k; i < 12; i++) b[i] = 0;
  Key r;
  r.lo = vld1q_u8_x2((const u8*)b);
  r.hi.val[0] = vld1q_u8((const u8*)(b + 8));
  r.hi.val[1] = last(x, y);
  return r;
}
FORCE_INLINE u64 place(const Key& k, u32 drop) {
  const uint8x16_t none = vdupq_n_u8(0);
  uint8x16_t h = vaesmcq_u8(vaeseq_u8(k.lo.val[0], k.hi.val[1]));
  h = vaesmcq_u8(vaeseq_u8(h, k.lo.val[1]));
  h = vaesmcq_u8(vaeseq_u8(h, k.hi.val[0]));
  h = vaesmcq_u8(vaeseq_u8(h, none));
  return vgetq_lane_u64(vreinterpretq_u64_u8(h), 0) >> drop;
}
FORCE_INLINE bool is_key(const u32* e, const Key& k) {
  const u8* p = (const u8*)e;
  const uint8x16_t x = vorrq_u8(vorrq_u8(veorq_u8(vld1q_u8(p), k.lo.val[0]), veorq_u8(vld1q_u8(p + 16), k.lo.val[1])),
                                veorq_u8(vld1q_u8(p + 32), k.hi.val[0]));
  const uint64x2_t y = vreinterpretq_u64_u8(x);
  // Not the two words that are the entry's own.
  const u64 z = load64(p + 48) ^ vgetq_lane_u64(vreinterpretq_u64_u8(k.hi.val[1]), 0);
  return (vgetq_lane_u64(y, 0) | vgetq_lane_u64(y, 1) | z) == 0;
}
FORCE_INLINE void put_key(u32* e, const Key& k) {   // the entry's own words become 0
  vst1q_u8_x2((u8*)e, k.lo);
  vst1q_u8_x2((u8*)(e + 8), k.hi);
}
FORCE_INLINE Kept keep(const Key& k) {
  Kept r;
  put_key(r.w, k);
  return r;
}
FORCE_INLINE Key kept(const Kept& k) { return Key{vld1q_u8_x2((const u8*)k.w), vld1q_u8_x2((const u8*)(k.w + 8))}; }
#else
struct Half {
  u64 q[4];
};
struct Key {
  Half lo, hi;
};
FORCE_INLINE Key far_key(u64 m, const u32* src, u32 x, u32 y) {
  u32 b[16] = {0};
  collect(m, src, b);
  b[12] = x;
  b[13] = y;
  Key k;
  memcpy(&k, b, 64);
  return k;
}
FORCE_INLINE Key near_key(u64 m, const u32* src, u32 x, u32 y) { return far_key(m, src, x, y); }
FORCE_INLINE u64 place(const Key& k, u32 drop) {
  u64 h = mum(k.lo.q[0] ^ k.hi.q[2] ^ 0x243F6A8885A308D3ull, k.lo.q[1] ^ 0x13198A2E03707344ull);
  h ^= mum(k.lo.q[2] ^ 0xA4093822299F31D0ull, k.lo.q[3] ^ 0x082EFA98EC4E6C89ull);
  if (k.hi.q[0] | k.hi.q[1]) h ^= mum(k.hi.q[0] ^ 0x452821E638D01377ull, k.hi.q[1] ^ 0xBE5466CF34E90C6Cull);
  return h * 0x9E3779B97F4A7C15ull >> drop;
}
FORCE_INLINE bool is_key(const u32* e, const Key& k) {
  u64 d = 0;
  for (u32 i = 0; i < 4; i++) d |= load64(e + 2 * i) ^ k.lo.q[i];
  for (u32 i = 0; i < 3; i++) d |= load64(e + 8 + 2 * i) ^ k.hi.q[i];   // not the two words that are the entry's own
  return d == 0;
}
FORCE_INLINE void put_key(u32* e, const Key& k) { memcpy(e, &k, 64); }   // the entry's own words become 0
FORCE_INLINE Kept keep(const Key& k) {
  Kept r;
  memcpy(&r, &k, 64);
  return r;
}
FORCE_INLINE Key kept(const Kept& k) {
  Key r;
  memcpy(&r, &k, 64);
  return r;
}
#endif

// Which of 16 bytes are t: the i-th sets bit i * STEP, or some of the bits up
// to the next one's. In plain C++ a byte may also be said to be t if one before
// it is.
#if VEC_AVX2
const u32 STEP = 1;
FORCE_INLINE u64 which(const u8* p, u8 t) {
  return (u32)_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_loadu_si128((const __m128i*)p), _mm_set1_epi8((char)t)));
}
#elif VEC_NEON
const u32 STEP = 4;
FORCE_INLINE u64 which(const u8* p, u8 t) {
  const uint16x8_t x = vreinterpretq_u16_u8(vceqq_u8(vld1q_u8(p), vdupq_n_u8(t)));
  return vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(x, 4)), 0) & 0x1111111111111111ull;
}
#else
const u32 STEP = 1;
FORCE_INLINE u64 which(const u8* p, u8 t) {
  const u64 one = 0x0101010101010101ull, top = one << 7;
  u64 r = 0;
  for (u32 i = 0; i < 2; i++) {
    const u64 x = load64(p + 8 * i) ^ (one * t);
    r |= ((((x - one) & ~x & top) >> 7) * 0x0102040810204080ull >> 56) << (8 * i);
  }
  return r;
}
#endif

// ---------------------------------------------------------------------------
// Text by the 32 bytes, where there are vectors.
#if VEC_AVX2
#define VEC_TEXT 1
typedef __m256i Text;
FORCE_INLINE Text text(const u8* p) { return _mm256_loadu_si256((const __m256i*)p); }
FORCE_INLINE Text add(Text x, Text y) { return _mm256_add_epi8(x, y); }
// Bit i: the bytes i are equal; byte i is a decimal digit.
FORCE_INLINE u32 same(Text x, Text y) { return (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, y)); }
FORCE_INLINE u32 digits(Text x) {
  x = _mm256_sub_epi8(x, _mm256_set1_epi8('0'));
  return same(_mm256_min_epu8(x, _mm256_set1_epi8(9)), x);
}
// Two numbers, x of m digits that end before p and y of n that end before q.
// Both have one to nine. Sixteen bytes before p and q are read.
FORCE_INLINE void two_numbers(const u8* p, u32 m, const u8* q, u32 n, u32* x, u32* y) {
  alignas(32) static const u8 LAST[32] = {0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,   0,
                                          255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255};
  auto both = [](const u8* a, const u8* b) {
    return _mm256_inserti128_si256(_mm256_castsi128_si256(_mm_loadu_si128((const __m128i*)a)), _mm_loadu_si128((const __m128i*)b), 1);
  };
  __m256i v = _mm256_and_si256(_mm256_sub_epi8(both(p - 16, q - 16), _mm256_set1_epi8('0')), both(LAST + m, LAST + n));
  v = _mm256_maddubs_epi16(v, _mm256_set1_epi16(10 | 1 << 8));
  v = _mm256_madd_epi16(v, _mm256_set1_epi32(100 | 1 << 16));
  v = _mm256_madd_epi16(_mm256_packus_epi32(v, v), _mm256_set1_epi32(10000 | 1 << 16));
  // Of each: the digits before the last eight, and these.
  v = _mm256_add_epi64(_mm256_mul_epu32(v, _mm256_set1_epi64x(100000000)), _mm256_srli_epi64(v, 32));
  *x = (u32)_mm_cvtsi128_si32(_mm256_castsi256_si128(v));
  *y = (u32)_mm_cvtsi128_si32(_mm256_extracti128_si256(v, 1));
}
#elif VEC_NEON
#define VEC_TEXT 1
typedef uint8x16x2_t Text;
FORCE_INLINE Text text(const u8* p) { return vld1q_u8_x2(p); }
FORCE_INLINE Text add(Text x, Text y) { return Text{{vaddq_u8(x.val[0], y.val[0]), vaddq_u8(x.val[1], y.val[1])}}; }
FORCE_INLINE u32 bits(uint8x16_t x, uint8x16_t y) {
  const uint8x16_t bit = vreinterpretq_u8_u64(vdupq_n_u64(0x8040201008040201ull));
  uint8x16_t r = vpaddq_u8(vandq_u8(x, bit), vandq_u8(y, bit));
  r = vpaddq_u8(r, r);
  return vgetq_lane_u32(vreinterpretq_u32_u8(vpaddq_u8(r, r)), 0);
}
FORCE_INLINE u32 same(Text x, Text y) { return bits(vceqq_u8(x.val[0], y.val[0]), vceqq_u8(x.val[1], y.val[1])); }
FORCE_INLINE u32 digits(Text x) {
  const uint8x16_t zero = vdupq_n_u8('0'), ten = vdupq_n_u8(10);
  return bits(vcltq_u8(vsubq_u8(x.val[0], zero), ten), vcltq_u8(vsubq_u8(x.val[1], zero), ten));
}
FORCE_INLINE u32 number(const u8* p, u32 n) {
  const u32 gone = n < 8 ? 64 - 8 * n : 0;
  u64 v = (load64(p - 8) ^ 0x3030303030303030ull) >> gone << gone;
  v = v * 10 + (v >> 8);
  v = ((v & 0x000000FF000000FFull) * 0x000F424000000064ull + ((v >> 16) & 0x000000FF000000FFull) * 0x0000271000000001ull) >> 32;
  return (u32)v + (n == 9 ? (p[-9] - '0') * 100000000u : 0);
}
FORCE_INLINE void two_numbers(const u8* p, u32 m, const u8* q, u32 n, u32* x, u32* y) {
  *x = number(p, m);
  *y = number(q, n);
}
#endif

}  // namespace vec
