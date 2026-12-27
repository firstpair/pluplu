// Names the kernel knows by spelling. Each gets an id even when the export
// never mentions it, so that the kernel can compare ids alone.
#pragma once
#include "store.h"

#define WK_NAMES(X) \
  X(Nat, "Nat") X(Nat_zero, "Nat.zero") X(Nat_succ, "Nat.succ") \
  X(Nat_add, "Nat.add") X(Nat_sub, "Nat.sub") X(Nat_mul, "Nat.mul") X(Nat_pow, "Nat.pow") \
  X(Nat_gcd, "Nat.gcd") X(Nat_mod, "Nat.mod") X(Nat_div, "Nat.div") \
  X(Nat_beq, "Nat.beq") X(Nat_ble, "Nat.ble") \
  X(Nat_land, "Nat.land") X(Nat_lor, "Nat.lor") X(Nat_xor, "Nat.xor") \
  X(Nat_shiftLeft, "Nat.shiftLeft") X(Nat_shiftRight, "Nat.shiftRight") \
  X(Bool, "Bool") X(Bool_true, "Bool.true") X(Bool_false, "Bool.false") \
  X(String, "String") X(ByteArray, "ByteArray") \
  X(ByteArray_size, "ByteArray.size") X(ByteArray_getAsNat, "ByteArray.getAsNat!") \
  X(Array_mk, "Array.mk") X(List_cons, "List.cons") X(List_nil, "List.nil") \
  X(UInt8, "UInt8") X(UInt8_ofNat, "UInt8.ofNat") \
  X(Decidable_decide, "Decidable.decide") X(eagerReduce, "eagerReduce") \
  X(Quot, "Quot") X(Quot_mk, "Quot.mk") X(Quot_lift, "Quot.lift") X(Quot_ind, "Quot.ind") \
  X(Eq, "Eq") X(Eq_refl, "Eq.refl") \
  X(nested, "_nested") X(dontcare, "dontcare") \
  X(u, "u") X(v, "v") X(rec, "rec") X(motive, "motive") X(t, "t") X(a, "a") \
  X(String_mk, "String.mk") X(String_ofList, "String.ofList") X(Char, "Char") X(Char_ofNat, "Char.ofNat") \
  X(List, "List") X(Array, "Array") \
  X(outParam, "outParam") X(semiOutParam, "semiOutParam") X(optParam, "optParam") X(autoParam, "autoParam") \
  X(alpha, "α") X(beta, "β") X(r, "r") X(f, "f") X(b, "b") X(q, "q") X(mk, "mk")

enum : u32 {
#define X(id, s) WKI_##id,
  WK_NAMES(X)
#undef X
  WKI_COUNT
};

struct WellKnown {
#define X(id, s) u32 id;
  WK_NAMES(X)
#undef X
};
extern WellKnown WK;
