// Names and universe levels of one worker.
//
// A worker keeps its own hash-consed levels: equal ids mean structurally
// equal levels. Levels of the export are imported on first use. The
// operations follow Lean 4.38: kernel/level.cpp for the constructors and
// substitution, Lean/Level.lean for normalize, isEquiv and geq.
#pragma once
#include "store.h"

// Thrown when a declaration is not accepted.
struct KernelError {
  const char* msg;
};
[[noreturn]] NOINLINE void kfail(const char* msg);

// ---------------------------------------------------------------------------
// Names. Ids below G.nnames are names of the export; a worker adds the names
// the kernel makes up itself (auxiliary types of nested inductives and such).
struct Names {
  Vec<NameEnt> loc;
  Vec<u32> tab;     // open addressing over local index + 1
  u32 mask = 0;
  Arena* arena = nullptr;

  FORCE_INLINE const NameEnt& ent(u32 id) const {
    return id < G.nnames ? G.names[id] : loc[id - G.nnames];
  }
  u32 str(u32 pre, const u8* s, size_t n);
  u32 str(u32 pre, const char* s) { return str(pre, (const u8*)s, strlen(s)); }
  u32 num(u32 pre, u64 v);
  // A new name that equals no other, however the export spells its own; s is
  // for messages. Names made under it are as private.
  u32 priv(const char* s);
  // The name with this prefix and the last component of `like`.
  u32 with_prefix(u32 pre, u32 like);
  // Lean's Name.appendAfter / appendIndexAfter (macro scopes aside).
  u32 append_after(u32 n, const char* suffix);
  u32 append_index_after(u32 n, u64 idx);
  u32 concat(u32 a, u32 b);                                   // a ++ b
  u32 replace_prefix(u32 n, u32 prefix, u32 new_prefix);
  bool is_prefix_of(u32 a, u32 b) const;                      // a is b or one of its prefixes
  // Lean's Name.cmp: -1, 0, 1.
  int cmp(u32 a, u32 b) const;
  void reset();

 private:
  u32 add(u32 pre, u32 len_kind, const u8* s, u64 v, u64 h);
  void grow();
};

// ---------------------------------------------------------------------------
// Levels.
typedef u32 Lv;

struct LEnt {
  u32 kind;   // L_ZERO .. L_PARAM
  u32 a, b;   // children, or a = name id of a parameter
  u32 info;   // bit 0: mentions a parameter; LI_*; bits 8..31: depth
};
enum : u32 {
  LI_ROW = 2,     // a row of the export says it,
  LI_TWICE = 4,   // or more than one
  LI_MADE = 8,    // a substitution has made it anew
};

struct Levels {
  Vec<LEnt> v;
  Vec<u32> tab;
  u32 mask = 0;
  Names* names = nullptr;
  u32* imp = nullptr;        // export level id -> local id + 1
  Vec<u32> imp_touched;
  Vec<u32> norm;             // local id -> normalize(id) + 1, or 0
  // Two normalized levels that are not the same, and in the last bit if they are
  // equal all the same. Nine of ten such questions have been asked just before.
  struct Answer { Lv a; u32 b; };
  Answer answers[256];
  // substitution in progress
  Vec<u32> sub_gen, sub_val;
  Vec<u8> sub_obj;
  u32 gen = 0;
  const u32* sub_names = nullptr;
  const Lv* sub_vals = nullptr;
  u32 sub_n = 0;
  bool sub_rows = true;
  // Does it matter how a level is written? It does in what a recursor is made of,
  // which is compared as written. Then what cannot be known is declined.
  bool exact = false;

  Lv zero = 0, one = 1;

  void init(Names* nm);
  void reset();

  FORCE_INLINE u32 kind(Lv l) const { return v[l].kind; }
  FORCE_INLINE bool has_param(Lv l) const { return v[l].info & 1; }
  FORCE_INLINE u32 depth(Lv l) const { return v[l].info >> 8; }

  Lv mk(u32 kind, u32 a, u32 b);            // as given, no simplification
  Lv succ(Lv a) { return mk(L_SUCC, a, 0); }
  Lv param(u32 name) { return mk(L_PARAM, name, 0); }
  Lv mk_max(Lv a, Lv b);                    // the kernel's mk_max
  Lv mk_imax(Lv a, Lv b);                   // the kernel's mk_imax
  Lv import(u32 gid);

  bool is_explicit(Lv l) const;
  bool is_not_zero(Lv l) const;             // never zero, whatever the parameters
  bool normalizes_to_zero(Lv l) const;
  Lv base(Lv l) const {                     // getLevelOffset
    while (v[l].kind == L_SUCC) l = v[l].a;
    return l;
  }
  u64 offset(Lv l) const {                  // getOffset
    u64 k = 0;
    while (v[l].kind == L_SUCC) { l = v[l].a; k++; }
    return k;
  }
  Lv add_offset(Lv l, u64 k) {
    while (k--) l = succ(l);
    return l;
  }

  // Substitute parameters names[i] := vals[i]. begin_subst starts a new
  // substitution; subst may then be called for any number of levels. `rows`: they
  // are written in the export like that, and not made by the kernel.
  void begin_subst(const u32* names_, const Lv* vals, u32 n, bool rows = true);
  Lv subst(Lv l) {
    Obj obj;
    return subst(l, &obj);
  }
  Lv instantiate(Lv l, const u32* names_, const Lv* vals, u32 n) {
    if (!has_param(l)) return l;
    begin_subst(names_, vals, n);
    return subst(l);
  }
  // A parameter of l that is not among ps, or NONE.
  u32 undef_param(Lv l, const u32* ps, u32 n) const;

  Lv normalize(Lv l);
  bool is_equiv(Lv a, Lv b);
  bool geq(Lv a, Lv b);

 private:
  // Which object Lean has where subst gives a level: the one that was there, one of
  // `vals`, or a new one.
  enum Obj : u8 { OWN, GIVEN, MADE };
  enum Same { YES, NO, MAYBE };
  Same same(Lv was, Lv is, Obj obj) const;
  Lv subst(Lv l, Obj* obj);

  void grow();
  bool norm_lt(Lv a, u64 ka, Lv b, u64 kb) const;
  void max_args(Lv l, bool normalized, Vec<Lv>& out);
  Lv normalize_core(Lv l);
  bool geq_go(Lv u, Lv w);
};
