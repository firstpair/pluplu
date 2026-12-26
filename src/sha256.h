// SHA-256 (FIPS 180-4), for the fingerprints of prelude definitions.
#pragma once
#include "base.h"

struct Sha256 {
  u32 h[8];
  u8 buf[64];
  u64 total = 0;
  u32 fill = 0;

  Sha256() { reset(); }
  void reset();
  void add(const void* p, size_t n);
  void add_u8(u8 v) { add(&v, 1); }
  void add_u32(u32 v) {
    u8 b[4] = {(u8)v, (u8)(v >> 8), (u8)(v >> 16), (u8)(v >> 24)};
    add(b, 4);
  }
  void add_u64(u64 v) {
    add_u32((u32)v);
    add_u32((u32)(v >> 32));
  }
  void finish(u8 out[32]);
};
