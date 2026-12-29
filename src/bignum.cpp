#include "bignum.h"

// ---------------------------------------------------------------------------
// Limb-array primitives.

static FORCE_INLINE BN* bn_new(Arena& A, size_t n) {
  if (n > 0x7FFFFFFFu) decline("natural number too large");
  BN* r = (BN*)A.alloc(8 + (n ? n : 1) * 8);
  r->n = (u32)n;
  r->nz = 0;
  return r;
}

const BN* bn_copy(Arena& A, const BN* a) {
  const size_t words = (size_t)a->n + a->nz;
  BN* r = bn_new(A, words);
  memcpy(r, a, 8 + words * 8);
  return r;
}

static FORCE_INLINE void bn_trim(BN* r) {
  u32 n = r->n;
  while (n && r->d[n - 1] == 0) n--;
  r->n = n;
}

static u64 add_n(u64* r, const u64* a, const u64* b, size_t n) {
  u64 c = 0;
  for (size_t i = 0; i < n; i++) {
    u128 t = (u128)a[i] + b[i] + c;
    r[i] = (u64)t;
    c = (u64)(t >> 64);
  }
  return c;
}

static u64 sub_n(u64* r, const u64* a, const u64* b, size_t n) {
  u64 bw = 0;
  for (size_t i = 0; i < n; i++) {
    u64 x = a[i], y = b[i];
    u64 d = x - y;
    u64 b1 = x < y;
    u64 e = d - bw;
    u64 b2 = d < bw;
    r[i] = e;
    bw = b1 | b2;
  }
  return bw;
}

static u64 add_1(u64* r, const u64* a, size_t n, u64 b) {
  size_t i = 0;
  for (; i < n; i++) {
    u64 s = a[i] + b;
    b = s < b;
    r[i] = s;
    if (!b) { i++; break; }
  }
  if (r != a && i < n) memcpy(r + i, a + i, (n - i) * sizeof(u64));
  return b;
}

static u64 sub_1(u64* r, const u64* a, size_t n, u64 b) {
  size_t i = 0;
  for (; i < n; i++) {
    u64 x = a[i];
    r[i] = x - b;
    b = x < b;
    if (!b) { i++; break; }
  }
  if (r != a && i < n) memcpy(r + i, a + i, (n - i) * sizeof(u64));
  return b;
}

static u64 mul_1(u64* r, const u64* a, size_t n, u64 b) {
  u64 c = 0;
  for (size_t i = 0; i < n; i++) {
    u128 t = (u128)a[i] * b + c;
    r[i] = (u64)t;
    c = (u64)(t >> 64);
  }
  return c;
}

static u64 addmul_1(u64* r, const u64* a, size_t n, u64 b) {
  u64 c = 0;
  for (size_t i = 0; i < n; i++) {
    u128 t = (u128)a[i] * b + r[i] + c;
    r[i] = (u64)t;
    c = (u64)(t >> 64);
  }
  return c;
}

static u64 submul_1(u64* r, const u64* a, size_t n, u64 b) {
  u64 c = 0;
  for (size_t i = 0; i < n; i++) {
    u128 t = (u128)a[i] * b + c;
    u64 lo = (u64)t;
    c = (u64)(t >> 64);
    u64 x = r[i];
    r[i] = x - lo;
    c += x < lo;
  }
  return c;
}

static int cmp_n(const u64* a, const u64* b, size_t n) {
  while (n--) {
    if (a[n] != b[n]) return a[n] < b[n] ? -1 : 1;
  }
  return 0;
}

// r[0..an+bn) = a * b, an >= bn >= 1, r disjoint from a and b.
static void mul_base(u64* r, const u64* a, size_t an, const u64* b, size_t bn) {
  r[an] = mul_1(r, a, an, b[0]);
  for (size_t j = 1; j < bn; j++) r[an + j] = addmul_1(r + j, a, an, b[j]);
}

static const size_t KARATSUBA = 28;

// r[0..2n) = a * b for n-limb a and b. s is scratch of kara_scratch(n) limbs.
static size_t kara_scratch(size_t n) { return 8 * n + 256; }

static void kara(u64* r, const u64* a, const u64* b, size_t n, u64* s) {
  if (n < KARATSUBA) { mul_base(r, a, n, b, n); return; }
  size_t h = n / 2, m = n - h;            // low half h limbs, high half m >= h
  const u64 *a0 = a, *a1 = a + h, *b0 = b, *b1 = b + h;
  u64* sa = s;                            // m + 1 limbs
  u64* sb = s + (m + 1);                  // m + 1 limbs
  u64* z1 = s + 2 * (m + 1);              // 2m + 2 limbs
  u64* rest = s + 4 * (m + 1);
  sa[m] = add_n(sa, a1, a0, h);
  if (m > h) sa[m] = add_1(sa + h, a1 + h, m - h, sa[m]);
  sb[m] = add_n(sb, b1, b0, h);
  if (m > h) sb[m] = add_1(sb + h, b1 + h, m - h, sb[m]);
  kara(r, a0, b0, h, rest);               // z0, 2h limbs
  kara(r + 2 * h, a1, b1, m, rest);       // z2, 2m limbs
  kara(z1, sa, sb, m + 1, rest);          // (a0 + a1)(b0 + b1), 2m + 2 limbs
  // z1 -= z0 + z2
  u64 bw = sub_n(z1, z1, r, 2 * h);
  bw = sub_1(z1 + 2 * h, z1 + 2 * h, 2 * m + 2 - 2 * h, bw);
  bw = sub_n(z1, z1, r + 2 * h, 2 * m);
  bw = sub_1(z1 + 2 * m, z1 + 2 * m, 2, bw);
  // r += z1 << (64 h); z1 has at most 2m + 1 significant limbs here
  size_t zl = 2 * m + 2;
  while (zl && z1[zl - 1] == 0) zl--;
  if (zl) {
    u64 c = add_n(r + h, r + h, z1, zl);
    if (c) add_1(r + h + zl, r + h + zl, 2 * n - h - zl, c);
  }
}

static u64 lshift(u64* r, const u64* a, size_t n, unsigned s) {
  if (s == 0) { if (r != a) memmove(r, a, n * 8); return 0; }
  u64 c = 0;
  for (size_t i = 0; i < n; i++) {
    u64 x = a[i];
    r[i] = (x << s) | c;
    c = x >> (64 - s);
  }
  return c;
}

// When the set bits of a are at least as far apart as the bit width
// of b, a*b is just a sequence of disjoint shifted copies of b. Two
// adjacent copies may still share one limb. If there is any overlap,
// the ordinary multiplication below overwrites the whole output.
static bool mul_shifts(u64* r, const u64* a, size_t an, const u64* b, size_t bn, u32 nz) {
  if (!b[bn - 1] || (a[an - 1] & (a[an - 1] - 1))) return false;
  const size_t width = bn * 64 - __builtin_clzll(b[bn - 1]);
  size_t end = 0;
  memset(r, 0, (an + bn) * 8);
  const size_t count = nz ? nz : an;
  for (size_t j = 0; j < count; ++j) {
    size_t i;
    if (nz) i = a[an + j];
    else {
      while (an - j >= 8 && !(a[j] | a[j + 1] | a[j + 2] | a[j + 3] |
                               a[j + 4] | a[j + 5] | a[j + 6] | a[j + 7])) j += 8;
      while (j < an && !a[j]) ++j;
      if (j == an) break;
      i = j;
    }
    if (a[i] & (a[i] - 1)) return false;
    const unsigned s = __builtin_ctzll(a[i]);
    const size_t bit = 64 * i + s;
    if (bit < end) return false;
    end = bit + width;
    const u64 prev = r[i];
    r[i + bn] = lshift(r + i, b, bn, s);
    r[i] |= prev;
  }
  return true;
}

static size_t nonzero_limbs(const u64* a, size_t n) {
  size_t k = 0;
  for (size_t i = 0; i < n; i++) k += a[i] != 0;
  return k;
}
// The product by the limbs of a that are not 0: powers of two, and numbers that
// are tables of bits of which a column was cut out, have few of these.
static void mul_sparse(u64* r, const u64* a, size_t an, const u64* b, size_t bn, u32 nz = 0) {
  memset(r, 0, (an + bn) * 8);
  const size_t count = nz ? nz : an;
  for (size_t j = 0; j < count; ++j) {
    const size_t i = nz ? a[an + j] : j;
    if (!a[i]) continue;
    const u64 c = addmul_1(r + i, b, bn, a[i]);
    if (c) add_1(r + i + bn, r + i + bn, an - i, c);
  }
}

// r[0..an+bn) = a * b, an >= bn >= 1, r disjoint from the inputs.
static void mul_any(u64* r, const u64* a, size_t an, const u64* b, size_t bn, u32 nz = 0) {
  if (an >= 8) {
    if (bn > 1 && mul_shifts(r, a, an, b, bn, nz)) return;
    // What the other ways take, in products of two limbs: three quarters of it
    // with each step of Karatsuba's.
    size_t each = bn;
    for (size_t x = bn; x >= KARATSUBA; x /= 2) each -= each / 4;
    const size_t all = an * each;
    const size_t count = nz ? nz : nonzero_limbs(a, an);
    if ((count * (bn + 6) + an) * 5 < all * 4) { mul_sparse(r, a, an, b, bn, nz); return; }
    if ((nonzero_limbs(b, bn) * (an + 6) + bn) * 5 < all * 4) { mul_sparse(r, b, bn, a, an); return; }
  }
  if (bn < KARATSUBA) { mul_base(r, a, an, b, bn); return; }
  u64* s = (u64*)xmalloc((kara_scratch(bn) + 2 * bn) * 8);
  u64* t = s + kara_scratch(bn);          // 2 bn limbs for one partial product
  if (an == bn) {
    kara(r, a, b, bn, s);
    xfree(s);
    return;
  }
  memset(r, 0, (an + bn) * 8);
  size_t off = 0;
  while (an - off >= bn) {
    kara(t, a + off, b, bn, s);
    u64 c = add_n(r + off, r + off, t, 2 * bn);
    if (c) add_1(r + off + 2 * bn, r + off + 2 * bn, an + bn - off - 2 * bn, c);
    off += bn;
  }
  size_t rem = an - off;
  if (rem) {
    // b is the longer operand now
    u64* u = (u64*)xmalloc((rem + bn) * 8);
    mul_any(u, b, bn, a + off, rem);
    u64 c = add_n(r + off, r + off, u, rem + bn);
    (void)c;                               // the product fits in an + bn limbs
    xfree(u);
  }
  xfree(s);
}

// 128 by 64 division for a normalized divisor (top bit set) and hi < d.
static u64 div128(u64 hi, u64 lo, u64 d, u64* rem) {
  const u64 b = (u64)1 << 32;
  u64 dn1 = d >> 32, dn0 = d & 0xFFFFFFFFu;
  u64 un1 = lo >> 32, un0 = lo & 0xFFFFFFFFu;
  u64 q1 = hi / dn1, rhat = hi - q1 * dn1;
  while (q1 >= b || q1 * dn0 > b * rhat + un1) {
    q1--;
    rhat += dn1;
    if (rhat >= b) break;
  }
  u64 un21 = hi * b + un1 - q1 * d;
  u64 q0 = un21 / dn1;
  rhat = un21 - q0 * dn1;
  while (q0 >= b || q0 * dn0 > b * rhat + un0) {
    q0--;
    rhat += dn1;
    if (rhat >= b) break;
  }
  *rem = un21 * b + un0 - q0 * d;
  return q1 * b + q0;
}

// Reciprocal of a normalized limb: floor((2^128 - 1) / d) - 2^64.
static u64 invert_limb(u64 d) {
  u64 r;
  return div128(~d, ~(u64)0, d, &r);
}

// (u1, u0) / d with u1 < d, d normalized, v its reciprocal.
static FORCE_INLINE u64 div_preinv(u64 u1, u64 u0, u64 d, u64 v, u64* rem) {
  u128 q = (u128)v * u1 + (((u128)u1 << 64) | u0);
  u64 q1 = (u64)(q >> 64) + 1, q0 = (u64)q;
  u64 r = u0 - q1 * d;
  if (r > q0) { q1--; r += d; }
  if (UNLIKELY(r >= d)) { q1++; r -= d; }
  *rem = r;
  return q1;
}

static void rshift(u64* r, const u64* a, size_t n, unsigned s) {
  if (s == 0) { if (r != a) memmove(r, a, n * 8); return; }
  if (!n) return;
  size_t i = 0;
  for (; i + 4 < n; i += 4) {
    r[i]     = (a[i]     >> s) | (a[i + 1] << (64 - s));
    r[i + 1] = (a[i + 1] >> s) | (a[i + 2] << (64 - s));
    r[i + 2] = (a[i + 2] >> s) | (a[i + 3] << (64 - s));
    r[i + 3] = (a[i + 3] >> s) | (a[i + 4] << (64 - s));
  }
  for (; i + 1 < n; i++) r[i] = (a[i] >> s) | (a[i + 1] << (64 - s));
  r[i] = a[i] >> s;
}

// q[0..an) = a / d, returns the remainder. q may alias a.
static u64 divrem_1(u64* q, const u64* a, size_t an, u64 d) {
  unsigned s = (unsigned)__builtin_clzll(d);
  u64 dn = d << s;
  u64 v = invert_limb(dn);
  u64 r = 0;
  if (s == 0) {
    for (size_t i = an; i-- > 0;) q[i] = div_preinv(r, a[i], dn, v, &r);
    return r;
  }
  // shift on the fly: the top partial limb first
  r = a[an - 1] >> (64 - s);
  for (size_t i = an; i-- > 0;) {
    u64 lo = i > 0 ? a[i - 1] : 0;
    u64 u0 = (a[i] << s) | (i > 0 ? lo >> (64 - s) : 0);
    q[i] = div_preinv(r, u0, dn, v, &r);
  }
  return r >> s;
}

// Knuth D. a has an limbs, b has bn limbs, an >= bn >= 2, b[bn-1] != 0.
// q gets an - bn + 1 limbs, r gets bn limbs.
static void divrem(u64* q, u64* r, const u64* a, size_t an, const u64* b, size_t bn) {
  unsigned s = (unsigned)__builtin_clzll(b[bn - 1]);
  u64* un = (u64*)xmalloc((an + 1 + bn) * 8);
  u64* vn = un + an + 1;
  un[an] = lshift(un, a, an, s);
  lshift(vn, b, bn, s);
  u64 v1 = vn[bn - 1], v2 = vn[bn - 2];
  u64 vinv = invert_limb(v1);
  for (size_t j = an - bn + 1; j-- > 0;) {
    u64 u2 = un[j + bn], u1 = un[j + bn - 1], u0 = un[j + bn - 2];
    u64 qhat, rhat;
    bool over = false;
    if (UNLIKELY(u2 >= v1)) {
      qhat = ~(u64)0;
      rhat = u1 + v1;
      over = rhat < u1;
    } else {
      qhat = div_preinv(u2, u1, v1, vinv, &rhat);
    }
    if (!over) {
      u128 p = (u128)qhat * v2;
      u128 rr = ((u128)rhat << 64) | u0;
      while (p > rr) {
        qhat--;
        p -= v2;
        u64 nr = rhat + v1;
        if (nr < rhat) break;
        rhat = nr;
        rr = ((u128)rhat << 64) | u0;
      }
    }
    u64 borrow = submul_1(un + j, vn, bn, qhat);
    u64 top = un[j + bn];
    un[j + bn] = top - borrow;
    if (UNLIKELY(top < borrow)) {
      qhat--;
      u64 c = add_n(un + j, un + j, vn, bn);
      un[j + bn] += c;
    }
    q[j] = qhat;
  }
  rshift(r, un, bn, s);
  xfree(un);
}

// ---------------------------------------------------------------------------
// Construction.

const BN* bn_from_u64(Arena& A, u64 v) {
  BN* r = bn_new(A, 1);
  r->d[0] = v;
  r->n = v ? 1 : 0;
  return r;
}

const BN* bn_from_limbs(Arena& A, const u64* d, size_t n) {
  while (n && d[n - 1] == 0) n--;
  BN* r = bn_new(A, n);
  if (n) memcpy(r->d, d, n * 8);
  return r;
}

const BN* bn_from_bytes_le(Arena& A, const u8* s, size_t len) {
  size_t n = (len + 7) / 8;
  BN* r = bn_new(A, n);
  if (n) {
    r->d[n - 1] = 0;
    memcpy(r->d, s, len);
  }
  bn_trim(r);
  return r;
}

static const u64 TEN19 = 10000000000000000000ull;

// Value of at most 19 decimal digits.
static u64 dec_chunk(const u8* s, size_t len) {
  u64 v = 0;
  for (size_t i = 0; i < len; i++) v = v * 10 + (u64)(s[i] - '0');
  return v;
}

// out gets the limbs of the decimal number s; returns the limb count. out
// must hold len / 19 + 2 limbs. Quadratic; used for short runs.
static size_t dec_simple(u64* out, const u8* s, size_t len) {
  size_t n = 0;
  size_t first = len % 19;
  size_t i = 0;
  if (first) {
    u64 v = dec_chunk(s, first);
    if (v) out[n++] = v;
    i = first;
  }
  for (; i < len; i += 19) {
    u64 c = mul_1(out, out, n, TEN19);
    if (c) out[n++] = c;
    u64 v = dec_chunk(s + i, 19);
    if (n == 0) { if (v) out[n++] = v; continue; }
    u64 c2 = add_1(out, out, n, v);
    if (c2) out[n++] = c2;
  }
  return n;
}

struct PowTen {
  u64* d;
  size_t n;
};

// Divide and conquer for long literals. chunks = len / 19 exactly.
static size_t dec_split(u64* out, const u8* s, size_t len, PowTen* pows, int level) {
  // level: this piece is at most 19 << level digits
  if (level <= 6 || len <= (size_t)19 << 6) return dec_simple(out, s, len);
  size_t lo_digits = (size_t)19 << (level - 1);
  if (len <= lo_digits) return dec_split(out, s, len, pows, level - 1);
  size_t hi_digits = len - lo_digits;
  size_t hcap = hi_digits / 19 + 8, lcap = lo_digits / 19 + 8;
  u64* hi = (u64*)xmalloc((hcap + lcap) * 8);
  u64* lo = hi + hcap;
  size_t hn = dec_split(hi, s, hi_digits, pows, level - 1);
  size_t ln = dec_split(lo, s + hi_digits, lo_digits, pows, level - 1);
  const PowTen& p = pows[level - 1];
  size_t n = 0;
  if (hn) {
    if (hn >= p.n) mul_any(out, hi, hn, p.d, p.n); else mul_any(out, p.d, p.n, hi, hn);
    n = hn + p.n;
    while (n && out[n - 1] == 0) n--;
  }
  if (ln) {
    if (n < ln) { memset(out + n, 0, (ln - n) * 8); n = ln; }
    u64 c = add_n(out, out, lo, ln);
    if (c) {
      if (n > ln) c = add_1(out + ln, out + ln, n - ln, c);
      if (c) out[n++] = c;
    }
  }
  xfree(hi);
  return n;
}

const BN* bn_from_decimal(Arena& A, const u8* s, size_t len) {
  while (len && *s == '0') { s++; len--; }
  if (len <= 19) return bn_from_u64(A, dec_chunk(s, len));
  size_t cap = len / 19 + 8;
  if (len <= (size_t)19 << 7) {
    u64* tmp = (u64*)xmalloc(cap * 8);
    size_t n = dec_simple(tmp, s, len);
    const BN* r = bn_from_limbs(A, tmp, n);
    xfree(tmp);
    return r;
  }
  // powers 10^(19 * 2^k)
  int level = 0;
  while (((size_t)19 << level) < len) level++;
  PowTen* pows = (PowTen*)xmalloc(sizeof(PowTen) * (size_t)(level + 1));
  pows[0].d = (u64*)xmalloc(8);
  pows[0].d[0] = TEN19;
  pows[0].n = 1;
  for (int k = 1; k < level; k++) {
    size_t pn = pows[k - 1].n;
    pows[k].d = (u64*)xmalloc(2 * pn * 8);
    mul_any(pows[k].d, pows[k - 1].d, pn, pows[k - 1].d, pn);
    size_t n = 2 * pn;
    while (n && pows[k].d[n - 1] == 0) n--;
    pows[k].n = n;
  }
  u64* tmp = (u64*)xmalloc((cap + 4) * 8);
  size_t n = dec_split(tmp, s, len, pows, level);
  const BN* r = bn_from_limbs(A, tmp, n);
  xfree(tmp);
  for (int k = 0; k < level; k++) xfree(pows[k].d);
  xfree(pows);
  return r;
}

// ---------------------------------------------------------------------------
// Queries.

int bn_cmp(const BN* a, const BN* b) {
  if (a->n != b->n) return a->n < b->n ? -1 : 1;
  return cmp_n(a->d, b->d, a->n);
}

u64 bn_bits(const BN* a) {
  if (a->n == 0) return 0;
  return (u64)a->n * 64 - (u64)__builtin_clzll(a->d[a->n - 1]);
}

u64 bn_hash(const BN* a) { return hash_bytes((const u8*)a->d, (size_t)a->n * 8, 0x6e61745f6c6974ull); }

// ---------------------------------------------------------------------------
// Arithmetic.

const BN* bn_add(Arena& A, const BN* a, const BN* b) {
  if (a->n < b->n) { const BN* t = a; a = b; b = t; }
  if (b->n == 0) return a;
  BN* r = bn_new(A, (size_t)a->n + 1);
  // No common bits means no carry in or out. On the first possible
  // carry, add this whole group and the rest in the ordinary way.
  size_t i = 0;
  for (; i + 4 <= b->n; i += 4) {
    u64 x0 = a->d[i],     y0 = b->d[i];
    u64 x1 = a->d[i + 1], y1 = b->d[i + 1];
    u64 x2 = a->d[i + 2], y2 = b->d[i + 2];
    u64 x3 = a->d[i + 3], y3 = b->d[i + 3];
    if ((x0 & y0) | (x1 & y1) | (x2 & y2) | (x3 & y3)) break;
    r->d[i]     = x0 | y0; r->d[i + 1] = x1 | y1;
    r->d[i + 2] = x2 | y2; r->d[i + 3] = x3 | y3;
  }
  u64 c = add_n(r->d + i, a->d + i, b->d + i, b->n - i);
  c = add_1(r->d + b->n, a->d + b->n, a->n - b->n, c);
  r->d[a->n] = c;
  r->n = a->n + (c ? 1 : 0);
  return r;
}

const BN* bn_sub(Arena& A, const BN* a, const BN* b) {
  if (bn_cmp(a, b) <= 0) return bn_from_u64(A, 0);
  if (b->n == 0) return a;
  BN* r = bn_new(A, a->n);
  u64 bw = sub_n(r->d, a->d, b->d, b->n);
  sub_1(r->d + b->n, a->d + b->n, a->n - b->n, bw);
  bn_trim(r);
  return r;
}

const BN* bn_succ(Arena& A, const BN* a) {
  BN* r = bn_new(A, (size_t)a->n + 1);
  u64 c = a->n ? add_1(r->d, a->d, a->n, 1) : 1;
  r->d[a->n] = c;
  r->n = a->n + (c ? 1 : 0);
  return r;
}

const BN* bn_pred(Arena& A, const BN* a) {
  CHECK(a->n > 0);
  BN* r = bn_new(A, a->n);
  sub_1(r->d, a->d, a->n, 1);
  bn_trim(r);
  return r;
}

const BN* bn_mul(Arena& A, const BN* a, const BN* b) {
  if (a->n == 0 || b->n == 0) return bn_from_u64(A, 0);
  if (a->n < b->n) { const BN* t = a; a = b; b = t; }
  BN* r = bn_new(A, (size_t)a->n + b->n);
  if (b->n == 1) {
    r->d[a->n] = mul_1(r->d, a->d, a->n, b->d[0]);
  } else {
    mul_any(r->d, a->d, a->n, b->d, b->n, a->nz);
  }
  bn_trim(r);
  return r;
}

void bn_divmod(Arena& A, const BN* a, const BN* b, const BN** qo, const BN** ro) {
  if (b->n == 0) {
    if (qo) *qo = bn_from_u64(A, 0);
    if (ro) *ro = a;
    return;
  }
  if (bn_cmp(a, b) < 0) {
    if (qo) *qo = bn_from_u64(A, 0);
    if (ro) *ro = a;
    return;
  }
  if (b->n == 1) {
    u64* q = (u64*)xmalloc((size_t)a->n * 8);
    u64 rem = divrem_1(q, a->d, a->n, b->d[0]);
    if (qo) *qo = bn_from_limbs(A, q, a->n);
    if (ro) *ro = bn_from_u64(A, rem);
    xfree(q);
    return;
  }
  size_t qn = (size_t)a->n - b->n + 1;
  u64* q = (u64*)xmalloc((qn + b->n) * 8);
  u64* r = q + qn;
  divrem(q, r, a->d, a->n, b->d, b->n);
  if (qo) *qo = bn_from_limbs(A, q, qn);
  if (ro) *ro = bn_from_limbs(A, r, b->n);
  xfree(q);
}

const BN* bn_div(Arena& A, const BN* a, const BN* b) {
  const BN* q;
  bn_divmod(A, a, b, &q, nullptr);
  return q;
}

const BN* bn_mod(Arena& A, const BN* a, const BN* b) {
  const BN* r;
  bn_divmod(A, a, b, nullptr, &r);
  return r;
}

static u64 gcd64(u64 a, u64 b) {
  if (a == 0) return b;
  if (b == 0) return a;
  int sh = __builtin_ctzll(a | b);
  a >>= __builtin_ctzll(a);
  for (;;) {
    b >>= __builtin_ctzll(b);
    if (a > b) { u64 t = a; a = b; b = t; }
    b -= a;
    if (b == 0) break;
  }
  return a << sh;
}

const BN* bn_gcd(Arena& A, const BN* a, const BN* b) {
  if (a->n == 0) return b;
  if (b->n == 0) return a;
  if (a->n == 1 && b->n == 1) return bn_from_u64(A, gcd64(a->d[0], b->d[0]));
  // Euclid on scratch copies; only the result goes to the caller's arena.
  Arena T((size_t)1 << 16);
  const BN* x = a;
  const BN* y = b;
  if (bn_cmp(x, y) < 0) { const BN* t = x; x = y; y = t; }
  int rounds = 0;
  Arena U((size_t)1 << 16);
  Arena* cur = &T;
  Arena* other = &U;
  while (y->n > 1) {
    const BN* r = bn_mod(*cur, x, y);
    x = y;
    y = r;
    if (++rounds == 64) {
      // copy the live pair over and recycle the scratch
      rounds = 0;
      const BN* nx = bn_from_limbs(*other, x->d, x->n);
      const BN* ny = bn_from_limbs(*other, y->d, y->n);
      cur->reset();
      Arena* t = cur; cur = other; other = t;
      x = nx;
      y = ny;
    }
  }
  const BN* res;
  if (y->n == 0) {
    res = bn_from_limbs(A, x->d, x->n);
  } else {
    u64 q0;
    u64 yv = y->d[0];
    u64* q = (u64*)xmalloc((size_t)x->n * 8);
    q0 = divrem_1(q, x->d, x->n, yv);
    xfree(q);
    res = bn_from_u64(A, gcd64(yv, q0));
  }
  T.free_all();
  U.free_all();
  return res;
}

const BN* bn_pow(Arena& A, const BN* a, u64 e) {
  if (e == 0) return bn_from_u64(A, 1);
  if (a->n == 0) return bn_from_u64(A, 0);
  if (a->n == 1 && a->d[0] == 1) return a;
  if (a->n == 1 && a->d[0] == 2) return bn_shl(A, bn_from_u64(A, 1), e);
  Arena T((size_t)1 << 16);
  const BN* base = a;
  const BN* acc = nullptr;
  for (;;) {
    if (e & 1) acc = acc ? bn_mul(T, acc, base) : base;
    e >>= 1;
    if (!e) break;
    base = bn_mul(T, base, base);
  }
  const BN* r = bn_from_limbs(A, acc->d, acc->n);
  T.free_all();
  return r;
}

const BN* bn_shl(Arena& A, const BN* a, u64 k) {
  if (a->n == 0 || k == 0) return a;
  u64 limbs = k / 64;
  unsigned s = (unsigned)(k % 64);
  u64 total = (u64)a->n + limbs + 1;
  if (total > 0x7FFFFFFFu) decline("natural number too large");
  BN* r = bn_new(A, (size_t)total);
  memset(r->d, 0, (size_t)limbs * 8);
  r->d[a->n + limbs] = lshift(r->d + limbs, a->d, a->n, s);
  bn_trim(r);
  return r;
}

const BN* bn_shr(Arena& A, const BN* a, u64 k) {
  u64 limbs = k / 64;
  if (limbs >= a->n) return bn_from_u64(A, 0);
  if (k == 0) return a;
  unsigned s = (unsigned)(k % 64);
  size_t n = a->n - (size_t)limbs;
  BN* r = bn_new(A, n);
  rshift(r->d, a->d + limbs, n, s);
  bn_trim(r);
  return r;
}

// FTLC benefits from several independent operations per loop.
template <class F>
static inline void combine(u64* r, const u64* a, const u64* b, size_t n, F f) {
  size_t i = 0;
  for (; i + 8 <= n; i += 8) {
    r[i]     = f(a[i],     b[i]);
    r[i + 1] = f(a[i + 1], b[i + 1]);
    r[i + 2] = f(a[i + 2], b[i + 2]);
    r[i + 3] = f(a[i + 3], b[i + 3]);
    r[i + 4] = f(a[i + 4], b[i + 4]);
    r[i + 5] = f(a[i + 5], b[i + 5]);
    r[i + 6] = f(a[i + 6], b[i + 6]);
    r[i + 7] = f(a[i + 7], b[i + 7]);
  }
  for (; i < n; i++) r[i] = f(a[i], b[i]);
}

const BN* bn_and(Arena& A, const BN* a, const BN* b) {
  size_t n = a->n < b->n ? a->n : b->n;
  BN* r = bn_new(A, n);
  combine(r->d, a->d, b->d, n, [](u64 x, u64 y) { return x & y; });
  bn_trim(r);
  return r;
}

// Masks reused to take columns out of a table often leave most
// limbs zero. The optional index is local to this immutable number.
const BN* bn_index(Arena& A, const BN* mask) {
  const size_t n = mask->n;
  if (n < 128 || mask->nz) return mask;
  const size_t count = nonzero_limbs(mask->d, n);
  if (count > n / 8) return mask;
  BN* r = bn_new(A, n + count);
  r->n = mask->n;
  memcpy(r->d, mask->d, n * 8);
  for (u32 i = 0; i < n; ++i) if (r->d[i]) r->d[n + r->nz++] = i;
  return r;
}

// (a >> k) & mask. Do not construct the limbs discarded by the mask.
const BN* bn_shr_and(Arena& A, const BN* a, u64 k, const BN* mask) {
  if (k / 64 >= a->n || !mask->n) return bn_from_u64(A, 0);
  const u64* x = a->d + k / 64;
  const size_t left = a->n - k / 64;
  const size_t n = left < mask->n ? left : mask->n;
  const unsigned s = (unsigned)(k % 64);
  if (mask->nz) {
    // Build the index past the maximum possible end of the digits.
    // A shorter result can still be sparse and used in a product.
    BN* r = bn_new(A, n + (mask->nz < n ? mask->nz : n));
    r->n = 0;
    memset(r->d, 0, n * 8);
    for (u32 j = 0; j < mask->nz; ++j) {
      const size_t i = mask->d[mask->n + j];
      if (i >= n) break;
      u64 v = x[i] >> s;
      if (s && i + 1 < left) v |= x[i + 1] << (64 - s);
      v &= mask->d[i];
      if (v) {
        r->d[i] = v;
        r->d[n + r->nz++] = i;
        r->n = i + 1;
      }
    }
    memmove(r->d + r->n, r->d + n, r->nz * 8);
    return r;
  }
  BN* r = bn_new(A, n);
  if (!s) combine(r->d, x, mask->d, n, [](u64 u, u64 v) { return u & v; });
  else {
    size_t i = 0;
    for (; i < n && i + 1 < left; ++i)
      r->d[i] = ((x[i] >> s) | (x[i + 1] << (64 - s))) & mask->d[i];
    if (i < n) r->d[i] = (x[i] >> s) & mask->d[i];
  }
  bn_trim(r);
  return r;
}

const BN* bn_or(Arena& A, const BN* a, const BN* b) {
  if (a->n < b->n) { const BN* t = a; a = b; b = t; }
  BN* r = bn_new(A, a->n);
  combine(r->d, a->d, b->d, b->n, [](u64 x, u64 y) { return x | y; });
  if (a->n > b->n) memcpy(r->d + b->n, a->d + b->n, (a->n - b->n) * sizeof(u64));
  return r;
}

const BN* bn_xor(Arena& A, const BN* a, const BN* b) {
  if (a->n < b->n) { const BN* t = a; a = b; b = t; }
  BN* r = bn_new(A, a->n);
  combine(r->d, a->d, b->d, b->n, [](u64 x, u64 y) { return x ^ y; });
  if (a->n > b->n) memcpy(r->d + b->n, a->d + b->n, (a->n - b->n) * sizeof(u64));
  bn_trim(r);
  return r;
}

char* bn_to_decimal(const BN* a) {
  if (a->n == 0) {
    char* z = (char*)xmalloc(2);
    z[0] = '0';
    z[1] = 0;
    return z;
  }
  size_t n = a->n;
  u64* t = (u64*)xmalloc(n * 8);
  memcpy(t, a->d, n * 8);
  size_t cap = n * 20 + 2;
  char* buf = (char*)xmalloc(cap);
  size_t pos = cap;
  buf[--pos] = 0;
  while (n) {
    u64 rem = divrem_1(t, t, n, TEN19);
    while (n && t[n - 1] == 0) n--;
    for (int i = 0; i < 19; i++) {
      buf[--pos] = (char)('0' + rem % 10);
      rem /= 10;
      if (n == 0 && rem == 0) break;
    }
  }
  xfree(t);
  memmove(buf, buf + pos, cap - pos);
  return buf;
}
