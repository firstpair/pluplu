// Natural numbers of any size. FTLC ships no GMP, so this is our own.
#pragma once
#include "base.h"

// An immutable natural number: n limbs, least significant first, no leading
// zero limb. Zero has n == 0.
struct BN {
  u32 n;
  u32 nz;  // if nonzero, d[n..n+nz) gives the positions of all nonzero limbs in order
  u64 d[1];
};

// Results are allocated in the arena given.
const BN* bn_from_u64(Arena& A, u64 v);
const BN* bn_from_limbs(Arena& A, const u64* d, size_t n);   // normalizes
const BN* bn_copy(Arena& A, const BN* a);                  // preserves an optional limb index
// Decimal digits only; the caller has validated them. Leading zeros allowed.
const BN* bn_from_decimal(Arena& A, const u8* s, size_t len);
const BN* bn_from_bytes_le(Arena& A, const u8* s, size_t len);

inline bool bn_is_zero(const BN* a) { return a->n == 0; }
inline bool bn_fits_u64(const BN* a) { return a->n <= 1; }
inline u64 bn_low(const BN* a) { return a->n ? a->d[0] : 0; }
int bn_cmp(const BN* a, const BN* b);
inline bool bn_eq(const BN* a, const BN* b) {
  return a->n == b->n && memcmp(a->d, b->d, (size_t)a->n * 8) == 0;
}
u64 bn_bits(const BN* a);                 // position of the top bit plus one
inline size_t bn_bytes(const BN* a) { return (size_t)a->n * 8; }
u64 bn_hash(const BN* a);

const BN* bn_add(Arena& A, const BN* a, const BN* b);
const BN* bn_sub(Arena& A, const BN* a, const BN* b);   // truncated at zero
const BN* bn_mul(Arena& A, const BN* a, const BN* b);
// Lean's conventions: x / 0 = 0 and x % 0 = x.
const BN* bn_div(Arena& A, const BN* a, const BN* b);
const BN* bn_mod(Arena& A, const BN* a, const BN* b);
void bn_divmod(Arena& A, const BN* a, const BN* b, const BN** q, const BN** r);
const BN* bn_gcd(Arena& A, const BN* a, const BN* b);
const BN* bn_pow(Arena& A, const BN* a, u64 e);
const BN* bn_shl(Arena& A, const BN* a, u64 k);
const BN* bn_shr(Arena& A, const BN* a, u64 k);
// Return a copy with a limb index when this is a large sparse mask.
const BN* bn_index(Arena& A, const BN* mask);
const BN* bn_shr_and(Arena& A, const BN* a, u64 k, const BN* mask);
const BN* bn_and(Arena& A, const BN* a, const BN* b);
const BN* bn_or(Arena& A, const BN* a, const BN* b);
const BN* bn_xor(Arena& A, const BN* a, const BN* b);
const BN* bn_succ(Arena& A, const BN* a);
const BN* bn_pred(Arena& A, const BN* a);               // requires a > 0
// Decimal text, for messages and tests. Returns a malloc'ed C string.
char* bn_to_decimal(const BN* a);
