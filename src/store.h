// The frozen store: every name, level, expression and declaration of the
// export, with all that is worked out about them, written while the file is
// read and then shared by all workers without locks: nothing in it changes
// once read_export has returned, but for Task::careful and the notes of
// constant rows, which order.cpp settles before the workers start.
#pragma once
#include "base.h"
#include "bignum.h"

// ---------------------------------------------------------------------------
// Expressions. One 16-byte node per row of the export, at the row's own id.

enum Tag : u32 {
  T_BVAR = 0,   // a = index (saturating)
  T_SORT,       // a = level id
  T_CONST,      // a = name id, (b, c) = pointer to level list [n, l1..ln]
  T_APP,        // a = function, b = argument, c = more of what it reads, see SUP_MORE
  T_LAM,        // a = binder type, b = body, c = binder name | binder info << 30
  T_PI,         // same
  T_LET,        // a = type, b = value, c = body; F_X = nondep
  T_PROJ,       // a = structure name id, b = field index (saturating), c = structure expr
  T_NAT,        // F_X clear: (a, b) = value below 2^64; F_X set: (a, b) = const BN*
  T_STR,        // (a, b) = const Str*
  T_BYTES,      // (a, b) = const Str*
  T_MDATA,      // a = expr
  T_FVAR,       // local stores only: a = free variable id
};

static const u32 F_READY = 1u << 4;    // the flags and the field above bit 8 are there (the reader's concern)
static const u32 F_LPARAM = 1u << 5;   // mentions a universe parameter
static const u32 F_FVAR = 1u << 6;     // mentions a free variable (local stores only)
static const u32 F_LET = 1u << 6;      // is or contains a let (rows of the export only)
static const u32 F_X = 1u << 7;        // tag-specific
// Local stores keep the loose bound variable range above bit 8.
static const u32 LBR_SHIFT = 8;
static const u32 LBR_SAT = 0xFFFFFFu;  // saturating
// Rows of the export keep there which loose bound variables the row reads:
// bit i for variable i below 23, exactly; bit 23 says that some variable from
// the 23rd on may be read, and then bit 22 may be set without a read. A clear
// bit always means "not read"; no bit at all means a closed term.
static const u32 SUP_SHIFT = 8;
static const u32 SUP_BITS = 23;
static const u32 SUP_OVF = 1u << 23;
// An application with bit 23 says in its c which ones: bit i for variable
// 23 + i, exactly, and bit 22 is exact too. SUP_MORE instead: not known here.
static const u32 SUP_MORE = 1u << 31;

struct Node {
  u32 w, a, b, c;
};

FORCE_INLINE u32 node_tag(u32 w) { return w & 15u; }
FORCE_INLINE u32 node_lbr(u32 w) { return w >> LBR_SHIFT; }
FORCE_INLINE u32 node_sup(u32 w) { return w >> SUP_SHIFT; }
// What a binder's body reads, seen from outside the binder.
FORCE_INLINE u32 sup_under_binder(u32 m) {
  return ((m & (SUP_OVF - 1)) >> 1) | ((m & SUP_OVF) ? (SUP_OVF | (SUP_OVF >> 1)) : 0);
}
FORCE_INLINE u64 node_u64(const Node& n) { return (u64)n.a | ((u64)n.b << 32); }
FORCE_INLINE const void* node_ptr(const Node& n) { return (const void*)(uintptr_t)node_u64(n); }
FORCE_INLINE const u32* const_levels(const Node& n) {
  return (const u32*)(uintptr_t)((u64)n.b | ((u64)n.c << 32));
}
FORCE_INLINE u32 binder_name(const Node& n) { return n.c & 0x3FFFFFFFu; }
FORCE_INLINE u32 binder_info(const Node& n) { return n.c >> 30; }

// ---------------------------------------------------------------------------
// Names and levels.

// kind in the top 2 bits of len_kind; NK_PRIVATE only in a worker's own names
enum : u32 { NK_STR = 0, NK_NUM = 1, NK_BIGNUM = 2, NK_PRIVATE = 3 };
struct NameEnt {
  u32 pre;        // prefix name id; 0 is the anonymous name
  u32 len_kind;   // low 30 bits: byte length (string, or digits of a big number)
  union {
    const u8* str;
    u64 num;
  };
};
FORCE_INLINE u32 name_kind(const NameEnt& e) { return e.len_kind >> 30; }
FORCE_INLINE u32 name_len(const NameEnt& e) { return e.len_kind & 0x3FFFFFFFu; }

enum : u32 { L_ZERO = 0, L_SUCC, L_MAX, L_IMAX, L_PARAM };
struct LevelEnt {
  u32 kind;
  u32 a;   // child, or the parameter's name id
  u32 b;
};

// ---------------------------------------------------------------------------
// Declarations.

enum DKind : u8 { DK_AXIOM = 0, DK_DEF, DK_THM, DK_OPAQUE, DK_QUOT, DK_INDUCT, DK_CTOR, DK_REC };
enum : u8 { SAFE = 0, UNSAFE = 1, PARTIAL = 2 };
enum : u8 { HINT_OPAQUE = 0, HINT_ABBREV = 1, HINT_REGULAR = 2 };
enum : u8 {
  // inductive types
  IF_REC = 1, IF_REFLEXIVE = 2, IF_IMPREDICATIVE = 4, IF_K = 8, IF_PROJECTIONS = 16, IF_ETA = 32,
  IF_LARGE_ELIM = 64,
  // recursors
  RF_K = 1,
};
enum : u32 { QK_TYPE = 0, QK_CTOR, QK_LIFT, QK_IND };

struct Decl {
  u32 name;
  u32 type;
  u32 value;         // def, thm, opaque; NONE otherwise
  u32 nlp;
  const u32* lps;    // universe parameter names
  u8 kind;
  u8 safety;         // UNSAFE and PARTIAL declarations are neither checked nor visible
  u8 hint;
  u8 flags;
  u32 height;        // HINT_REGULAR
  u32 task;          // the record this came from, in file order
  // induct: numParams, numIndices, numNested, -     ctor: induct name, cidx, numParams, numFields
  // rec: numParams, numIndices, numMotives, numMinors     quot: kind
  u32 n1, n2, n3, n4;
  // induct: [nall, all.., nctors, ctors..]   rec: [nall, all.., nrules, (ctor, nfields, rhs)..]
  // def, thm, opaque: [nall, all..]
  const u32* ext;
};

enum TaskKind : u8 { TK_DECL = 0, TK_INDUCT = 1 };
struct Task {
  u32 first;         // first declaration id
  u32 ntypes;        // TK_INDUCT: the record's types, then its ctors, then its recs
  u32 nctors;
  u32 nrecs;
  u32 rows_end;      // expressions the file defines before this record
  u8 kind;
  u8 careful;        // set by file_order_is_replayable: only the reference kernel may check it
};

// In Store::crefs, in place of a name: the row is a literal of this kind.
static const u32 CREF_BYTES = 0xFFFFFFFCu;
static const u32 CREF_NAT = 0xFFFFFFFDu;
static const u32 CREF_STR = 0xFFFFFFFEu;

// ---------------------------------------------------------------------------
// The store.

struct Store {
  Node* nodes = nullptr;
  u32 nnodes = 0;
  u32 node_cap = 0;
  NameEnt* names = nullptr;
  u32 nnames = 0;       // including the anonymous name 0
  u32 name_cap = 0;
  LevelEnt* levels = nullptr;
  u32 nlevels = 0;      // including level 0 (zero)
  u32 level_cap = 0;
  u8* level_flags = nullptr;   // per level: 1 = mentions a parameter
  Decl* decls = nullptr;
  u32 ndecls = 0;
  Task* tasks = nullptr;
  u32 ntasks = 0;
  u32* decl_of_name = nullptr; // name id -> declaration id, or NONE
  int format = 32;      // 31: export format 3.1 (Lean 4.37 rules); 32: format 3.2 (4.38)
  bool dup_names = false;
  // name index: (prefix, component) -> id
  u32* name_index = nullptr;
  u32 name_index_mask = 0;
  u64* lets = nullptr;  // (expression id << 32) | binder name, sorted
  u32 nlets = 0;
  u64* crefs = nullptr; // (expression id << 32) | name or CREF_*, sorted: constant and literal rows
  u64 ncrefs = 0;
  u64 file_size = 0;
  u64 nlines = 0;
};

extern Store G;

// Result of reading: 0 ok, EXIT_REJECT for a malformed export.
int read_export(const char* path, int threads, bool verbose);

// Find the name with this prefix and string component, or NONE.
u32 find_name_str(u32 pre, const u8* s, size_t len);
u32 find_name_num(u32 pre, u64 v);
// Find a dotted name such as "Nat.add".
u32 find_name_path(const char* dotted);
bool name_eq_content(u32 a, u32 b);
// The binder name of the let at this expression id.
u32 export_let_name(u32 gid);
// Printable form, for messages. Returns a malloc'ed string.
char* name_to_string(u32 id);

// UTF-8 as Lean's String.fromUTF8? accepts it.
bool valid_utf8(const u8* s, size_t n);
