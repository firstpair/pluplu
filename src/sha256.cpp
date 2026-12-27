#include "sha256.h"
#include <string.h>

static const u32 K256[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

static FORCE_INLINE u32 rotr(u32 x, u32 k) { return (x >> k) | (x << (32 - k)); }

static void compress(u32 h[8], const u8* p) {
  u32 w[64];
  for (int i = 0; i < 16; i++) {
    u32 x;
    memcpy(&x, p + 4 * i, 4);
    w[i] = __builtin_bswap32(x);
  }
  for (int i = 16; i < 64; i++) {
    const u32 x = w[i - 15], y = w[i - 2];
    w[i] = w[i - 16] + (rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)) + w[i - 7] + (rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10));
  }
  u32 a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], k = h[7];
  // One round. The next one has the variables' names moved on by one, so that
  // none of the values has to move.
  auto round = [&](u32 a, u32 b, u32 c, u32& d, u32 e, u32 f, u32 g, u32& k, int i) __attribute__((always_inline)) {
    k += K256[i] + w[i] + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + (g ^ (e & (f ^ g)));
    d += k;
    k += (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) | (c & (a | b)));
  };
  for (int i = 0; i < 64; i += 8) {
    round(a, b, c, d, e, f, g, k, i);
    round(k, a, b, c, d, e, f, g, i + 1);
    round(g, k, a, b, c, d, e, f, i + 2);
    round(f, g, k, a, b, c, d, e, i + 3);
    round(e, f, g, k, a, b, c, d, i + 4);
    round(d, e, f, g, k, a, b, c, i + 5);
    round(c, d, e, f, g, k, a, b, i + 6);
    round(b, c, d, e, f, g, k, a, i + 7);
  }
  h[0] += a;
  h[1] += b;
  h[2] += c;
  h[3] += d;
  h[4] += e;
  h[5] += f;
  h[6] += g;
  h[7] += k;
}

void Sha256::reset() {
  h[0] = 0x6a09e667;
  h[1] = 0xbb67ae85;
  h[2] = 0x3c6ef372;
  h[3] = 0xa54ff53a;
  h[4] = 0x510e527f;
  h[5] = 0x9b05688c;
  h[6] = 0x1f83d9ab;
  h[7] = 0x5be0cd19;
  total = 0;
  fill = 0;
}

void Sha256::add(const void* pv, size_t n) {
  const u8* p = (const u8*)pv;
  total += n;
  if (fill) {
    u32 take = 64 - fill;
    if (take > n) take = (u32)n;
    memcpy(buf + fill, p, take);
    fill += take;
    p += take;
    n -= take;
    if (fill < 64) return;
    compress(h, buf);
    fill = 0;
  }
  while (n >= 64) {
    compress(h, p);
    p += 64;
    n -= 64;
  }
  if (n) {
    memcpy(buf, p, n);
    fill = (u32)n;
  }
}

void Sha256::finish(u8 out[32]) {
  const u64 bits = __builtin_bswap64(total * 8);
  buf[fill++] = 0x80;   // there is room: a full block is not kept
  if (fill > 56) {
    memset(buf + fill, 0, 64 - fill);
    compress(h, buf);
    fill = 0;
  }
  memset(buf + fill, 0, 56 - fill);
  memcpy(buf + 56, &bits, 8);
  compress(h, buf);
  for (int i = 0; i < 8; i++) {
    const u32 x = __builtin_bswap32(h[i]);
    memcpy(out + 4 * i, &x, 4);
  }
}
