// What the kernel may assume about the export's own prelude.
//
// Lean's kernel computes with number and string literals by rules of its own:
// `Nat.add 2 2` becomes `4` without unfolding `Nat.add`. Those rules are only
// right for the prelude Lean ships. An export brings its own prelude, so each
// rule is switched on only once this file's declarations are seen to justify
// it:
//
//   - number literals need `Nat` to be the two-constructor inductive type;
//   - `Nat.add`, `sub`, `mul`, `pow`, `beq`, `ble`, `shiftLeft`, `shiftRight`
//     are computed natively once their defining equations hold by the kernel's
//     own conversion, on variables, with the native rule off;
//   - `Nat.div`, `mod`, `gcd`, `land`, `lor`, `xor`, the byte array functions
//     and the `String` type have no such equations. They are recognised by a
//     fingerprint of the definition together with everything it depends on,
//     compared with the fingerprints of Lean releases.
//
// A rule that is not switched on is simply not used: the definition is
// unfolded like any other. A literal whose type is not Lean's is rejected.
#pragma once
#include "store.h"

enum NatOp : u32 {
  OP_ADD = 0, OP_SUB, OP_MUL, OP_POW, OP_GCD, OP_MOD, OP_DIV, OP_BEQ, OP_BLE,
  OP_LAND, OP_LOR, OP_XOR, OP_SHL, OP_SHR, OP_COUNT
};

enum : u8 {
  STR_BAD = 0,       // `String` is not shaped like Lean's: a string literal is an error
  STR_OK = 1,
  STR_UNKNOWN = 2,   // shaped like Lean's, but not a release that is known: decline
};

struct Prelude {
  bool nat_ok = false;        // number literals, `Nat.succ` on a literal, literal against constructor
  u32 native = 0;             // one bit per NatOp
  u8 str = STR_BAD;
  u8 bytes = STR_BAD;         // byte array literals (format 3.2), as `str`
  bool str_by_oflist = false; // format 3.1: a string literal stands for `String.ofList [..]`
  bool str_expand = false;    // format 3.1: and may be unfolded to it
  bool bytes_data = false;    // format 3.2: the data of a byte array literal
  bool ba_size = false;       // `ByteArray.size` on a literal
  bool ba_get = false;        // `ByteArray.getAsNat!` on a literal
  u32 list_get = NONE;        // List.get!Internal, once both cons equations hold
  FORCE_INLINE bool op(u32 o) const { return (native >> o) & 1u; }
};
extern Prelude P;

// Decide P from the export. Call once, after reading and before any checking.
// Runs kernel code: the calling thread needs a kernel-sized stack.
void prelude_admit(bool verbose);

// Print the fingerprints of this export's built-in definitions, in the form
// of the table in prelude.cpp.
void prelude_print_pins(const char* label);
void prelude_print_closure(const char* dotted);
