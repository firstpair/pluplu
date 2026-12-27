// The layouts of src/vec.h against a plain reading of the same text, for all
// lengths of the numbers and with every byte in every place of the 32.
//
//   c++ -std=c++23 -O2 -march=haswell tests/layout_test.cpp -o layout_test && ./layout_test
#include <stdio.h>
#include <string.h>
#include "../src/vec.h"

#if VEC_LAYOUT
static u64 seed = 88172645463325252ull;
static u32 any(u32 n) {
  seed ^= seed << 13, seed ^= seed >> 7, seed ^= seed << 17;
  return (u32)((seed >> 20) % n);
}
static bool digit(u8 c) { return c >= '0' && c <= '9'; }

struct Reading { bool ok; u32 a, b; const u8* end; };

// One number of at most nine digits. No 0 leads, and of nine the first is a 1.
static bool plain_number(const u8*& p, u32* x) {
  const u8* const s = p;
  u64 v = 0;
  while (digit(*p) && p - s < 10) v = v * 10 + (*p++ - '0');
  const u32 n = (u32)(p - s);
  *x = (u32)v;
  return n >= 1 && n <= 9 && (n == 1 || *s != '0') && (n < 9 || *s == '1');
}
static bool plain_word(const u8*& p, const char* s) {
  const size_t n = strlen(s);
  if (memcmp(p, s, n)) return false;
  p += n;
  return true;
}
// The 32 bytes have to be ASCII, whatever stands after the numbers.
static bool ascii(const u8* p) {
  for (u32 i = 0; i < 32; i++)
    if (p[i] >= 128) return false;
  return true;
}
static Reading plain(const u8* p, bool binder) {
  Reading r{false, 0, 0, nullptr};
  if (!ascii(p)) return r;
  if (!plain_number(p, &r.a) || !plain_word(p, binder ? ",\"name\":" : ",\"fn\":")) return r;
  const u8* const s = p;
  if (!plain_number(p, &r.b)) return r;
  if (binder && (p - s > 7 || !plain_word(p, ",\"type\":"))) return r;
  r.end = p;
  r.ok = binder || *p > '9';   // a sign has to follow, where the reader looks for the line's end
  return r;
}
// As Worker::app_lines and Worker::binder_line go about it.
static Reading fast(const u8* x, bool binder) {
  Reading r{false, 0, 0, nullptr};
  const vec::Text line = vec::text(x);
  const u32 signs = vec::after_digits(line);
  const u32 f = vec::first(signs), n = vec::first((u32)((u64)signs >> f >> (binder ? 6 : 4)));
  const vec::Layout& how = (binder ? vec::BINDER : vec::APP).v[f * 16 + n];
  r.end = binder ? x + f + n + 12 : x + f + n + 4;
  r.ok = !vec::top_bits(vec::wrong(line, how));
  vec::numbers(line, x + f + (binder ? 6 : 4), how, &r.a, &r.b);
  return r;
}

static u64 tried = 0, right = 0, bad = 0;
static void compare(const u8* text, bool binder) {
  const Reading p = plain(text, binder), f = fast(text, binder);
  tried++;
  right += p.ok;
  if (p.ok != f.ok || (p.ok && (p.a != f.a || p.b != f.b || p.end != f.end))) {
    if (bad++ < 10) printf("DIFFERS: %.40s: %d %u %u, expected %d %u %u\n", text, f.ok, f.a, f.b, p.ok, p.a, p.b);
  }
}
static u32 put(u8* t, u32 at, const char* s) { return memcpy(t + at, s, strlen(s)), at + (u32)strlen(s); }
static u32 put_digits(u8* t, u32 at, u32 n) {
  for (u32 i = 0; i < n; i++) t[at++] = (u8)('0' + (i == 0 && n > 1 ? (n == 9 ? 1 : 1 + any(9)) : any(10)));
  return at;
}

int main() {
  const char* AFTER[] = {"},\"ie\":123}\n{\"app\":{\"arg\":99999", "123456789}}\n{\"ie\":4711,\"lam\":{\"bi"};
  for (u32 binder = 0; binder < 2; binder++)
    for (u32 m = 0; m <= 11; m++)
      for (u32 n = 0; n <= 11; n++)
        for (u32 round = 0; round < 8; round++) {
          u8 t[128] = {0};
          u32 at = put_digits(t, 32, m);
          at = put(t, at, binder ? ",\"name\":" : ",\"fn\":");
          at = put_digits(t, at, n);
          if (binder) at = put(t, at, ",\"type\":");
          put(t, at, AFTER[binder]);
          compare(t + 32, binder);
          for (u32 i = 0; i < 40; i++) {
            const u8 old = t[32 + i];
            for (u32 c = 0; c < 256; c++) {
              t[32 + i] = (u8)c;
              compare(t + 32, binder);
            }
            // And two at once.
            for (u32 k = 0; k < 64; k++) {
              const u32 j = any(40);
              t[32 + i] = (u8)("0123456789:/,\"fnametyp"[any(22)]);
              const u8 other = t[32 + j];
              t[32 + j] = (u8)("0123456789:/,\"fnametyp"[any(22)]);
              compare(t + 32, binder);
              t[32 + j] = other;
            }
            t[32 + i] = old;
          }
        }
  // One number alone.
  for (u32 n = 0; n <= 11; n++)
    for (u32 round = 0; round < 64; round++) {
      u8 t[128] = {0};
      put(t, put_digits(t, 32, n), "}}\n{\"app\":{\"arg\":123,\"fn\":4}");
      for (u32 i = 0; i < 32; i++) {
        const u8 old = t[32 + i];
        for (u32 c = 0; c < 256; c++) {
          t[32 + i] = (u8)c;
          const u8* p = t + 32;
          u32 want = 0;
          const bool ok = ascii(p) && plain_number(p, &want) && *p > '9';
          const vec::Text x = vec::text(t + 32);
          const u32 m = vec::first(vec::after_digits(x));
          const vec::Layout& how = vec::SINGLE.v[m];
          const bool got = !vec::top_bits(vec::wrong(x, how));
          tried++;
          right += ok;
          if (ok != got || (ok && (vec::number(x, how) != want || t + 32 + m != p)))
            if (bad++ < 10) printf("DIFFERS: %.32s: %d %u, expected %d %u\n", t + 32, got, vec::number(x, how), ok, want);
        }
        t[32 + i] = old;
      }
    }
  printf("%llu texts, %llu of them lines, %llu differences\n", (unsigned long long)tried, (unsigned long long)right, (unsigned long long)bad);
  return bad != 0;
}
#else
int main() { printf("no layouts here\n"); }
#endif
