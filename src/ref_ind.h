// An inductive declaration as the kernel receives it.
#pragma once
#include "ref.h"

struct IT {
  u32 name;
  E type;
  u32 c0, nc;   // its constructors: names in cname, types in ctype
  bool impred, is_k, projs, eta, large;
  bool is_rec_hint, reflexive_hint;   // format 3.1 only: values stated by the export
};

struct IndDecl {
  const u32* lps = nullptr;
  u32 nlp = 0;
  u32 nparams = 0;
  Vec<IT> types;
  Vec<u32> cname;
  Vec<E> ctype;
};

// Lean's environment::add_inductive. On return K.env holds the constants of
// the block: its types, constructors and recursors.
void ref_add_inductive(RK& K, IndDecl& D);
