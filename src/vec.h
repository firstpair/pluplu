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
// With PLU_WIDE this is compiled for processors with AVX-512 (fast_wide.cpp).
#if defined(__AVX2__) && defined(__SSE4_2__)
#define VEC_AVX2 1
#ifdef PLU_WIDE
#define VEC_WIDE 1
#endif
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

// So many words are written at once: a run of cells that is spread to has room
// for a multiple of them.
#if VEC_WIDE
static const u32 BLOCK = 16;
// A load can have what a store on its way to the cache brings, if that one store
// brings all of it. If two bring a part each, it waits until both are there: that is
// some twenty cycles, and Zen 4 has two stores for the two halves of 64 bytes. A
// record is shorter than 64 bytes and a variable has four, so with loads of 64 bytes
// this kernel would wait at every step. Hence
//
//  - the first sixteen cells of a frame are written as one block whenever one is put
//    in front (put_front), and read by halves from where the block begins;
//  - of a record that may be new the words of eight bytes are read one by one: they
//    lie in one store each, whether it is the record's own or that of the next one;
//  - what is read by halves is written by halves, though only one word is new.
//
// Compilers put loads of neighbours together. These they have to leave alone.
typedef long long Half32 __attribute__((vector_size(32), aligned(4), may_alias));
FORCE_INLINE __m256i half(const void* p) { return (__m256i)*(const volatile Half32*)p; }
FORCE_INLINE __m512i join(__m256i lo, __m256i hi) { return _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1); }
FORCE_INLINE __m512i block(const void* p) { return join(half(p), half((const char*)p + 32)); }
FORCE_INLINE __m128i two_words(const char* p) {
  __m128i r;
  __asm__("vmovq %1, %0\n\tvpinsrq $1, %2, %0, %0" : "=&x"(r) : "m"(*(const u64*)p), "m"(*(const u64*)(p + 8)));
  return r;
}
FORCE_INLINE __m256i four_words(const char* p) {
  return _mm256_inserti128_si256(_mm256_castsi128_si256(two_words(p)), two_words(p + 16), 1);
}
// The cells of r that m selects, in order, then zeros; and the way back.
FORCE_INLINE __m512i pack(u32 m, __m512i r) { return _mm512_maskz_compress_epi32((__mmask16)m, r); }
FORCE_INLINE __m512i unpack(u32 m, __m512i r) { return _mm512_maskz_expand_epi32((__mmask16)m, r); }
// The first n <= 16 cells from there on. No other is read.
FORCE_INLINE __mmask16 first_cells(u32 n) { return (__mmask16)_bzhi_u32(0xFFFFu, n); }
FORCE_INLINE __m512i load_cells(const void* p, u32 n) { return _mm512_maskz_loadu_epi32(first_cells(n), p); }
// x, and the first 15 cells of r behind it; r without its first cell.
FORCE_INLINE __m512i in_front(u32 x, __m512i r) { return _mm512_alignr_epi32(r, _mm512_set1_epi32((int)x), 15); }
FORCE_INLINE __m512i behind_first(__m512i r) { return _mm512_alignr_epi32(_mm512_setzero_si512(), r, 1); }
// Where a frame's block begins from which the variables of m are read at once: at
// its first one, unless all of them lie further back.
FORCE_INLINE u32 block_of(u64 m) { return m >> 16 ? (u32)__builtin_ctzll(m) : 0; }
#else
static const u32 BLOCK = 8;
#endif

// Frames. A frame is a run of cells that grows at its front, and there are BLOCK
// cells behind it that may be read. These return where it begins then.
#if VEC_WIDE
static const bool IN_BLOCKS = true;
FORCE_INLINE u32* put_front(u32* t, u32 x) {
  const __m512i r = in_front(x, block(t));
  _mm512_storeu_si512(--t, r);
  return t;
}
// k cells from `from` on.
FORCE_INLINE u32* put_front(u32* t, const u32* from, u32 k) {
  if (UNLIKELY(k > 16)) {
    t -= k;
    u32 i = k & ~15u;
    for (u32 j = i; j < k; j++) t[j] = from[j];
    while (i) {
      i -= 16;
      _mm512_storeu_si512(t + i, block(from + i));
    }
    return t;
  }
  const __m512i r = _mm512_mask_expand_epi32(block(from), (__mmask16)(0xFFFFu << k), block(t));
  t -= k;
  _mm512_storeu_si512(t, r);
  return t;
}
// k cells whose values come later, by put_at.
FORCE_INLINE u32* leave_front(u32* t, u32 k) {
  if (UNLIKELY(k >= 16)) return t - k;
  const __m512i r = _mm512_maskz_expand_epi32((__mmask16)(0xFFFFu << k), block(t));
  t -= k;
  _mm512_storeu_si512(t, r);
  return t;
}
FORCE_INLINE void put_at(u32* t, u32 i, u32 x) {
  if (LIKELY(i < 16)) _mm512_storeu_si512(t, _mm512_mask_set1_epi32(block(t), (__mmask16)(1u << i), (int)x));
  else t[i] = x;
}
// n cells, and up to a multiple of BLOCK, but one block at the least, whatever is
// behind them.
FORCE_INLINE void copy_run(const u32* from, u32 n, u32* to) {
  if (UNLIKELY(!n)) _mm512_storeu_si512(to, _mm512_setzero_si512());
  for (u32 i = 0; i < n; i += 16) _mm512_storeu_si512(to + i, block(from + i));
}
// One or two arguments of a call, in an array.
FORCE_INLINE void put_two(u32* t, u32 x, u32 y) { _mm512_storeu_si512(t, _mm512_zextsi128_si512(_mm_cvtsi64_si128((long long)((u64)y << 32 | x)))); }
#else
static const bool IN_BLOCKS = false;
FORCE_INLINE u32* put_front(u32* t, u32 x) {
  *--t = x;
  return t;
}
FORCE_INLINE u32* put_front(u32* t, const u32* from, u32 k) {
  t -= k;
  for (u32 i = 0; i < k; i++) t[i] = from[i];
  return t;
}
FORCE_INLINE u32* leave_front(u32* t, u32 k) { return t - k; }
FORCE_INLINE void put_at(u32* t, u32 i, u32 x) { t[i] = x; }
FORCE_INLINE void copy_run(const u32* from, u32 n, u32* to) {
  for (u32 i = 0; i < n; i++) to[i] = from[i];
}
FORCE_INLINE void put_two(u32* t, u32 x, u32 y) {
  t[0] = x;
  t[1] = y;
}
#endif

// The words of src that m selects go to dst, in order; their number is
// returned. After them come zeros up to a multiple of eight words, at the least.
FORCE_INLINE u32 collect(u64 m, const u32* src, u32* dst) {
#if VEC_WIDE
  if (!m) return 0;
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  u32 k = 0;
  for (;; src += 16) {
    _mm512_storeu_si512(dst + k, pack((u32)m, block(src)));
    k += count(m & 0xFFFFu);
    m >>= 16;
    if (LIKELY(!m)) return k;
  }
#elif VEC_AVX2 || VEC_NEON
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
  memset(dst + k, 0, (8 - k % 8) * 4);
  return k;
#endif
}

// The same, and *most becomes the largest of these words; there is at least one.
FORCE_INLINE u32 collect(u64 m, const u32* src, u32* dst, u32* most) {
#if VEC_WIDE
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  u32 k = 0;
  __m512i top = _mm512_setzero_si512();
  for (;; src += 16) {
    const __m512i x = pack((u32)m, block(src));
    _mm512_storeu_si512(dst + k, x);
    top = _mm512_max_epu32(top, x);
    k += count(m & 0xFFFFu);
    m >>= 16;
    if (LIKELY(!m)) break;
  }
  const __m256i h = _mm256_max_epu32(_mm512_castsi512_si256(top), _mm512_extracti64x4_epi64(top, 1));
  __m128i t = _mm_max_epu32(_mm256_castsi256_si128(h), _mm256_extracti128_si256(h, 1));
  t = _mm_max_epu32(t, _mm_unpackhi_epi64(t, t));
  t = _mm_max_epu32(t, _mm_shuffle_epi32(t, 1));
  *most = (u32)_mm_cvtsi128_si32(t);
  return k;
#elif VEC_AVX2
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  u32 k = 0;
  __m256i top = _mm256_setzero_si256();
  for (;; src += 8) {
    const __m256i ix = _mm256_cvtepi8_epi32(_mm_loadl_epi64((const __m128i*)COLLECT.v[m & 255u]));
    __m256i x = _mm256_permutevar8x32_epi32(_mm256_loadu_si256((const __m256i*)src), ix);
    x = _mm256_andnot_si256(_mm256_srai_epi32(ix, 31), x);
    _mm256_storeu_si256((__m256i*)(dst + k), x);
    top = _mm256_max_epu32(top, x);
    k += count(m & 255u);
    m >>= 8;
    if (LIKELY(!m)) break;
  }
  __m128i t = _mm_max_epu32(_mm256_castsi256_si128(top), _mm256_extracti128_si256(top, 1));
  t = _mm_max_epu32(t, _mm_unpackhi_epi64(t, t));
  t = _mm_max_epu32(t, _mm_shuffle_epi32(t, 1));
  *most = (u32)_mm_cvtsi128_si32(t);
  return k;
#else
  const u32 k = collect(m, src, dst);
  u32 t = 0;
  for (u32 i = 0; i < k; i++) t = dst[i] > t ? dst[i] : t;
  *most = t;
  return k;
#endif
}

// The way back: the first word of src goes where m has its first bit, and so
// on. dst has room for the bits of m rounded up to a multiple of BLOCK. What
// goes to the other places means nothing. Returns how many words were taken.
FORCE_INLINE u32 spread(u64 m, const u32* src, u32* dst) {
  u32 k = 0;
#if VEC_WIDE
  for (; m; m >>= 16, dst += 16) {
    _mm512_storeu_si512(dst, unpack((u32)m, block(src + k)));
    k += count(m & 0xFFFFu);
  }
#elif VEC_AVX2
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

// One step of a hash of 32 bits.
FORCE_INLINE u64 step(u64 h, u64 x) {
#if VEC_AVX2
  return _mm_crc32_u64(h, x);
#else
  h = (h ^ x) * 0x9E3779B97F4A7C15ull;
  return (u32)(h ^ h >> 32);
#endif
}
// The content of a record is k words of 8 bytes at q. Four can always be read
// there, and what is not of the record is zero. Few records have more than four
// words, but how many a record has cannot be foretold: so for up to four no
// branch depends on it.
static const u32 AT_ONCE = 4;
#if VEC_WIDE
// What a record is made of can also be put together in a register: up to 16
// cells of four bytes, and zeros behind them. The sum of the products has each
// cell in its upper half, and the last step mixes all of its bits.
alignas(64) static const u64 ODD[8] = {0x9E3779B97F4A7C15ull, 0xC2B2AE3D27D4EB4Full, 0x1D8E4E27C47D124Full, 0x589965CC75374CC3ull,
                                       0x8EBC6AF09C88C6E3ull, 0xE7037ED1A0B428DBull, 0xA0761D6478BD642Full, 0xD6E8FEB86659FD93ull};
FORCE_INLINE u32 hash_cells(u64 h, __m512i r) {
  const __m512i p = _mm512_mullo_epi64(r, _mm512_load_si512(ODD));
  const __m256i a = _mm256_add_epi64(_mm512_castsi512_si256(p), _mm512_extracti64x4_epi64(p, 1));
  const __m128i b = _mm_add_epi64(_mm256_castsi256_si128(a), _mm256_extracti128_si256(a, 1));
  return (u32)_mm_crc32_u64(h, (u64)_mm_cvtsi128_si64(_mm_add_epi64(b, _mm_unpackhi_epi64(b, b))));
}
// The greatest of the sixteen.
FORCE_INLINE u32 greatest(__m512i r) {
  const __m256i a = _mm256_max_epu32(_mm512_castsi512_si256(r), _mm512_extracti64x4_epi64(r, 1));
  __m128i b = _mm_max_epu32(_mm256_castsi256_si128(a), _mm256_extracti128_si256(a, 1));
  b = _mm_max_epu32(b, _mm_unpackhi_epi64(b, b));
  return (u32)_mm_cvtsi128_si32(_mm_max_epu32(b, _mm_shuffle_epi32(b, 1)));
}
// The words of src that m selects, in order: the first sixteen of them.
FORCE_INLINE __m512i collect_cells(u64 m, const u32* src) {
  const u32 z = block_of(m);
  m >>= z;
  src += z;
  __m512i r = pack((u32)m, block(src));
  if (LIKELY(!(m >> 16))) return r;
  u32 k = count(m & 0xFFFFu);
  while (m >>= 16) {
    src += 16;
    r = _mm512_mask_expand_epi32(r, (__mmask16)(0xFFFFu << k), pack((u32)m, block(src)));
    k += count(m & 0xFFFFu);
    if (k >= 16) break;
  }
  return r;
}
FORCE_INLINE u32 hash_words(u32 w, const u64* q, u32 k) {
  u32 h = hash_cells(w, load_cells(q, 2 * (k < 8 ? k : 8)));
  for (u32 i = 8; UNLIKELY(i < k); i += 8) h = hash_cells(h, load_cells(q + i, 2 * (k - i < 8 ? k - i : 8)));
  return h;
}
#else
FORCE_INLINE u32 hash_words(u32 w, const u64* q, u32 k) {
#if VEC_AVX2 || VEC_NEON
#if VEC_AVX2
#define VEC_CRC(h, x) _mm_crc32_u64(h, x)
#else
#define VEC_CRC(h, x) (u64)__crc32cd((u32)(h), x)
#endif
  u64 a = VEC_CRC(VEC_CRC((u64)w, q[0]), q[1]);
  const u64 b = VEC_CRC(VEC_CRC((u64)0x243F6A88u, q[2]), q[3]);
  for (u32 i = AT_ONCE; UNLIKELY(i < k); i++) a = VEC_CRC(a, q[i]);
#undef VEC_CRC
  return (u32)((a * 0x9E3779B97F4A7C15ull + b * 0xC2B2AE3D27D4EB4Full) >> 32);
#else
  u64 h = mum(q[0] ^ 0x243F6A8885A308D3ull, q[1] ^ ((u64)w << 32) ^ 0x13198A2E03707344ull);
  h = mum(q[2] ^ h, q[3] ^ 0xA4093822299F31D0ull);
  for (u32 i = AT_ONCE; i < k; i++) h = mum(q[i] ^ h, 0xA4093822299F31D0ull);
  return (u32)(h >> 32);
#endif
}
#endif
// Are the k <= 4 words at r those at q? What is behind r's may be anything.
FORCE_INLINE bool same_words(const void* r, const u64* q, u32 k) {
#if VEC_WIDE
  const __mmask8 differ = _mm256_cmpneq_epi64_mask(_mm256_loadu_si256((const __m256i*)r), _mm256_loadu_si256((const __m256i*)q));
  return _bzhi_u32((u32)differ, k) == 0;
#elif VEC_AVX2
  const __m256i e = _mm256_cmpeq_epi8(_mm256_loadu_si256((const __m256i*)r), _mm256_loadu_si256((const __m256i*)q));
  return _bzhi_u32(~(u32)_mm256_movemask_epi8(e), 8 * k) == 0;
#else
  u64 d = load64(r) ^ q[0];
  for (u32 i = 1; i < AT_ONCE; i++) d |= (load64((const char*)r + 8 * i) & (u64)((i64)((u64)i - k) >> 63)) ^ q[i];
  return d == 0;
#endif
}
FORCE_INLINE void copy_words(void* to, const u64* q) {
#if VEC_AVX2
  _mm256_storeu_si256((__m256i*)to, _mm256_loadu_si256((const __m256i*)q));
#else
  memcpy(to, q, 8 * AT_ONCE);
#endif
}

// What a cache entry is found by: up to twelve values, then zeros, and two
// words more. An entry has these fourteen words first and two of its own after
// them, 64 bytes in all, and begins at a multiple of 64. A key is two halves
// so that it can be handed on in registers.
//
// Kept: a key that waits while its value is worked out. It has no alignment, for
// FTLC would look for an aligned place on the stack in every call. And FTLC lets
// no two inlined functions share a place on the stack. So a function with many
// lookups in it has one Kept, and hands it to all: only one of them can wait.
struct Kept { u32 w[16]; };
// A key's place in the cache is worked out from the first four of its values, its
// first copy and its substitution. The values of the innermost variables come
// first, and these change most: the others hardly ever tell two keys apart that
// are in use at the same time.
// near: the values are within twelve places of each other, which needs no
// memory to put them together, and there are no more than twelve.
FORCE_INLINE bool near(u64 m) { return !(m >> __builtin_ctzll(m) >> 12); }

#if VEC_WIDE
struct Key {
  __m512i all;   // the values, zeros behind them, and as an entry has them the two words more
  u64 own;       // these
};
FORCE_INLINE Key make_key(__m512i values, u32 x, u32 y) {
  const u64 own = (u64)y << 32 | x;
  return Key{_mm512_inserti32x4(values, _mm_cvtsi64_si128((long long)own), 3), own};
}
FORCE_INLINE Key near_key(u64 m, const u32* src, u32 x, u32 y) {
  const u32 z = block_of(m);
  return make_key(pack((u32)(m >> z), block(src + z)), x, y);
}
FORCE_INLINE Key far_key(u64 m, const u32* src, u32 x, u32 y) {
  __m512i v = _mm512_setzero_si512();
  for (u32 k = 0; m; m >>= 16, src += 16) {
    v = _mm512_mask_expand_epi32(v, (__mmask16)(0xFFFFu << k), pack((u32)m, block(src)));
    k += count(m & 0xFFFFu);
  }
  return make_key(v, x, y);
}
// Where the entry of a key is: its bits from the sixth on may be used.
FORCE_INLINE u64 place(const Key& k) {
  const __m128i a = _mm512_castsi512_si128(k.all);
  return _mm_crc32_u64(_mm_crc32_u64((u32)k.own, (u64)_mm_cvtsi128_si64(a)), (u64)_mm_extract_epi64(a, 1) ^ k.own);
}
FORCE_INLINE bool is_key(const u32* e, const Key& k) {
  const __mmask8 lo = _mm256_cmpneq_epi32_mask(_mm512_castsi512_si256(k.all), half(e));
  const __mmask8 hi = _mm256_cmpneq_epi32_mask(_mm512_extracti64x4_epi64(k.all, 1), half(e + 8));
  return !(_cvtmask16_u32(_mm512_kunpackb(hi, lo)) & 0x3FFFu);   // the last two words are the entry's own
}
FORCE_INLINE void put_key(u32* e, const Key& k) { _mm512_store_si512(e, k.all); }   // the entry's own words become 0
FORCE_INLINE void keep(const Key& k, Kept& r) { _mm512_storeu_si512(r.w, k.all); }
FORCE_INLINE Key kept(const Kept& k) { return Key{block(k.w), load64(k.w + 12)}; }
// Word i of an entry, one of its own two: 14 or 15.
FORCE_INLINE void put_own(u32* e, u32 i, u32 x) {
  const __m256i h = half(e + 8), y = _mm256_set1_epi32((int)x);
  _mm256_store_si256((__m256i*)(e + 8), i == 14 ? _mm256_blend_epi32(h, y, 1 << 6) : _mm256_blend_epi32(h, y, 1 << 7));
}
#elif VEC_AVX2
typedef __m256i Half;
struct Key {
  Half lo, hi;
  u64 own;   // the two words more, which are in hi as well
};
FORCE_INLINE __m256i pick(const u32* src, u32 m) {
  const __m256i ix = _mm256_cvtepi8_epi32(_mm_loadl_epi64((const __m128i*)COLLECT.v[m]));
  const __m256i x = _mm256_permutevar8x32_epi32(_mm256_loadu_si256((const __m256i*)src), ix);
  return _mm256_andnot_si256(_mm256_srai_epi32(ix, 31), x);
}
FORCE_INLINE Key near_key(u64 m, const u32* src, u32 x, u32 y) {
  const u32 z = (u32)__builtin_ctzll(m);
  m >>= z;
  src += z;
  const __m256i lo = pick(src, (u32)m & 255u);
  const u64 own = (u64)y << 32 | x;
  const __m128i o = _mm_cvtsi64_si128((long long)own);
  // This makes the other half zero by itself. FTLC would keep a zero for it in memory.
  if (LIKELY(!(m >> 8))) return Key{lo, _mm256_permute2x128_si256(_mm256_castsi128_si256(o), _mm256_castsi128_si256(o), 0x08), own};
  const u32 k = count(m & 255u);
  const __m256i up = _mm256_permutevar8x32_epi32(pick(src + 8, (u32)(m >> 8)),
                                                 _mm256_load_si256((const __m256i*)SHIFT.from[k]));
  const __m256i stay = _mm256_load_si256((const __m256i*)SHIFT.stay[k]);
  return Key{_mm256_or_si256(lo, _mm256_and_si256(up, stay)), _mm256_inserti128_si256(_mm256_andnot_si256(stay, up), o, 1), own};
}
FORCE_INLINE Key far_key(u64 m, const u32* src, u32 x, u32 y) {
  u32 b[24];
  const u32 k = collect(m, src, b);
  for (u32 i = k; i < 12; i++) b[i] = 0;
  b[12] = x;
  b[13] = y;
  b[14] = b[15] = 0;
  return Key{_mm256_loadu_si256((const __m256i*)b), _mm256_loadu_si256((const __m256i*)(b + 8)), (u64)y << 32 | x};
}
// Where the entry of a key is: its bits from the sixth on may be used.
FORCE_INLINE u64 place(const Key& k) {
  const __m128i a = _mm256_castsi256_si128(k.lo);
  return _mm_crc32_u64(_mm_crc32_u64((u32)k.own, (u64)_mm_cvtsi128_si64(a)), (u64)_mm_extract_epi64(a, 1) ^ k.own);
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
FORCE_INLINE void keep(const Key& k, Kept& r) {
  _mm256_storeu_si256((__m256i*)r.w, k.lo);
  _mm256_storeu_si256((__m256i*)(r.w + 8), k.hi);
}
FORCE_INLINE Key kept(const Kept& k) {
  return Key{_mm256_loadu_si256((const __m256i*)k.w), _mm256_loadu_si256((const __m256i*)(k.w + 8)), load64(k.w + 12)};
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
FORCE_INLINE u64 place(const Key& k) {
  const uint64x2_t a = vreinterpretq_u64_u8(k.lo.val[0]);
  const u64 own = vgetq_lane_u64(vreinterpretq_u64_u8(k.hi.val[1]), 0);
  return __crc32cd(__crc32cd((u32)own, vgetq_lane_u64(a, 0)), vgetq_lane_u64(a, 1) ^ own);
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
FORCE_INLINE void keep(const Key& k, Kept& r) { put_key(r.w, k); }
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
FORCE_INLINE u64 place(const Key& k) {
  return mum(k.lo.q[0] ^ k.hi.q[2] ^ 0x243F6A8885A308D3ull, k.lo.q[1] ^ 0x13198A2E03707344ull) * 0x9E3779B97F4A7C15ull >> 32;
}
FORCE_INLINE bool is_key(const u32* e, const Key& k) {
  u64 d = 0;
  for (u32 i = 0; i < 4; i++) d |= load64(e + 2 * i) ^ k.lo.q[i];
  for (u32 i = 0; i < 3; i++) d |= load64(e + 8 + 2 * i) ^ k.hi.q[i];   // not the two words that are the entry's own
  return d == 0;
}
FORCE_INLINE void put_key(u32* e, const Key& k) { memcpy(e, &k, 64); }   // the entry's own words become 0
FORCE_INLINE void keep(const Key& k, Kept& r) { memcpy(&r, &k, 64); }
FORCE_INLINE Key kept(const Kept& k) {
  Key r;
  memcpy(&r, &k, 64);
  return r;
}
#endif
#if !VEC_WIDE
FORCE_INLINE void put_own(u32* e, u32 i, u32 x) { e[i] = x; }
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
#define VEC_LAYOUT 1
typedef __m256i Text;
FORCE_INLINE Text text(const u8* p) { return _mm256_loadu_si256((const __m256i*)p); }
FORCE_INLINE Text add(Text x, Text y) { return _mm256_add_epi8(x, y); }
// Bit i: the bytes i are equal; byte i is a sign after the digits (and below 128).
FORCE_INLINE u32 same(Text x, Text y) { return (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi8(x, y)); }
FORCE_INLINE u32 after_digits(Text x) { return (u32)_mm256_movemask_epi8(_mm256_cmpgt_epi8(x, _mm256_set1_epi8('9'))); }
// The place of the first bit that is set, 32 if none is.
#if defined(__BMI__)
FORCE_INLINE u32 first(u32 x) { return (u32)_tzcnt_u32(x); }
#else
FORCE_INLINE u32 first(u32 x) { return x ? (u32)__builtin_ctz(x) : 32; }
#endif

// How 32 bytes of text go that begin with a number and have a second one behind
// known words, or only the one: what each byte may be, so that all of them are
// checked at once, and where the digits are. There is a layout for every length
// of the numbers, up to nine digits; of nine the first must be a 1. Text that a
// layout says nothing about has to be ASCII.
struct Layout {
  u8 low[32];    // the least that the byte may be
  u8 room[32];   // 127 less how much more it may be
  u8 pick[32];   // for either number, 16 bytes from its first digit: the last eight
  u32 more[8];   // what a ninth digit is worth
};
constexpr void put_number(Layout& t, u32 which, u32 at, u32 n) {
  for (u32 i = 0; i < n; i++) {
    const bool leads = i == 0 && n > 1;
    t.low[at + i] = leads ? '1' : '0';
    t.room[at + i] = (u8)(127 - (leads ? (n == 9 ? 0 : 8) : 9));
  }
  for (u32 i = 0; i < 8; i++) t.pick[16 * which + i] = (u8)(n + i >= 8 ? n + i - 8 : 0x80);
  t.more[4 * which] = n == 9 ? 100000000 : 0;
}
constexpr void put_words(Layout& t, u32 at, const char* s) {
  for (; *s; s++, at++) {
    t.low[at] = (u8)*s;
    t.room[at] = 127;
  }
}
constexpr Layout blank(bool any) {
  Layout t{};
  for (u32 i = 0; i < 32; i++) {
    t.room[i] = any ? 0 : 255;   // 255: no byte is right
    t.pick[i] = 0x80;
  }
  return t;
}
struct Layouts { Layout v[545]; };
// B,"fn":A by 16 times the place of the f and the number of digits of A.
constexpr Layouts make_app() {
  Layouts t{};
  for (Layout& x : t.v) x = blank(false);
  for (u32 m = 1; m <= 9; m++)
    for (u32 n = 1; n <= 9; n++) {
      Layout x = blank(true);
      put_number(x, 0, 0, m);
      put_words(x, m, ",\"fn\":");
      put_number(x, 1, m + 6, n);
      t.v[(m + 2) * 16 + n] = x;
    }
  return t;
}
// B,"name":N,"type": by 16 times the place of the n, and that of the t from N on.
constexpr Layouts make_binder() {
  Layouts t{};
  for (Layout& x : t.v) x = blank(false);
  for (u32 m = 1; m <= 9; m++)
    for (u32 n = 1; n <= 7; n++) {
      Layout x = blank(true);
      put_number(x, 0, 0, m);
      put_words(x, m, ",\"name\":");
      put_number(x, 1, m + 8, n);
      put_words(x, m + 8 + n, ",\"type\":");
      t.v[(m + 2) * 16 + n + 2] = x;
    }
  return t;
}
// One number by how many digits it has.
struct Single { Layout v[33]; };
constexpr Single make_single() {
  Single t{};
  for (Layout& x : t.v) x = blank(false);
  for (u32 n = 1; n <= 9; n++) {
    t.v[n] = blank(true);
    put_number(t.v[n], 0, 0, n);
  }
  return t;
}
alignas(64) inline constexpr Layouts APP = make_app();
alignas(64) inline constexpr Layouts BINDER = make_binder();
alignas(64) inline constexpr Single SINGLE = make_single();

// The top bits of the bytes that are not as the layout says.
FORCE_INLINE Text wrong(Text x, const Layout& t) {
  return _mm256_adds_epu8(_mm256_sub_epi8(x, _mm256_load_si256((const __m256i*)t.low)), _mm256_load_si256((const __m256i*)t.room));
}
FORCE_INLINE Text either(Text x, Text y) { return _mm256_or_si256(x, y); }
// The bytes of `all` where x and y differ; bit i: the top bit of byte i.
FORCE_INLINE Text differ(Text x, Text y, Text all) { return _mm256_andnot_si256(_mm256_cmpeq_epi8(x, y), all); }
FORCE_INLINE u32 top_bits(Text x) { return (u32)_mm256_movemask_epi8(x); }
// The numbers of a layout: x begins with the first, the second is at q.
FORCE_INLINE void numbers(Text x, const u8* q, const Layout& t, u32* first, u32* second) {
  __m256i v = _mm256_inserti128_si256(x, _mm_loadu_si128((const __m128i*)q), 1);
  v = _mm256_shuffle_epi8(_mm256_sub_epi8(v, _mm256_set1_epi8('0')), _mm256_load_si256((const __m256i*)t.pick));
  v = _mm256_maddubs_epi16(v, _mm256_set1_epi16(10 | 1 << 8));
  v = _mm256_madd_epi16(v, _mm256_set1_epi32(100 | 1 << 16));
  v = _mm256_madd_epi16(_mm256_packus_epi32(v, v), _mm256_set1_epi32(10000 | 1 << 16));
  v = _mm256_add_epi32(v, _mm256_load_si256((const __m256i*)t.more));
  *first = (u32)_mm_cvtsi128_si32(_mm256_castsi256_si128(v));
  *second = (u32)_mm_cvtsi128_si32(_mm256_extracti128_si256(v, 1));
}
FORCE_INLINE u32 number(Text x, const Layout& t) {
  __m128i v = _mm_shuffle_epi8(_mm_sub_epi8(_mm256_castsi256_si128(x), _mm_set1_epi8('0')), _mm_load_si128((const __m128i*)t.pick));
  v = _mm_maddubs_epi16(v, _mm_set1_epi16(10 | 1 << 8));
  v = _mm_madd_epi16(v, _mm_set1_epi32(100 | 1 << 16));
  v = _mm_madd_epi16(_mm_packus_epi32(v, v), _mm_set1_epi32(10000 | 1 << 16));
  return (u32)_mm_cvtsi128_si32(v) + t.more[0];
}

// "binderInfo":"K","body": by the last four bits of the second letter of K.
struct BinderInfo {
  u8 text[32];     // the first 32 bytes
  u64 rest, mask;  // those after them, and where there are any
  u32 need;        // a bit for each of the first 32
  u8 len, info;
};
struct BinderInfos { alignas(64) BinderInfo v[16]; };
constexpr BinderInfos make_infos() {
  BinderInfos t{};
  const char* names[] = {"default", "implicit", "strictImplicit", "instImplicit"};
  for (BinderInfo& x : t.v) x.need = ~0u, x.text[0] = 255;
  for (u32 k = 0; k < 4; k++) {
    BinderInfo x{};
    u32 n = 0;
    auto put = [&](const char* s) {
      for (; *s; s++, n++) {
        if (n < 32) x.text[n] = (u8)*s;
        else x.rest |= (u64)(u8)*s << (8 * (n - 32)), x.mask |= (u64)255 << (8 * (n - 32));
      }
    };
    put("\"binderInfo\":\"");
    put(names[k]);
    put("\",\"body\":");
    x.need = n >= 32 ? ~0u : (1u << n) - 1;
    x.len = (u8)n;
    x.info = (u8)k;
    t.v[names[k][1] & 15] = x;
  }
  return t;
}
inline constexpr BinderInfos BINDER_INFO = make_infos();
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
