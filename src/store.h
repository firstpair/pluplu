// The frozen store: every name, level, expression and declaration of the
// export, with all that is worked out about them, written while the file is
// read and then shared by all workers without locks: nothing in it changes
// once the workers start. Before that, implicit.cpp can add recursors the
// file leaves out and order.cpp settles Task::careful and the notes of
// constant rows.
#pragma once
#include "base.h"
#include "bignum.h"
#include <atomic>

// ---------------------------------------------------------------------------
// Expressions. One 24-byte record per row of the export, at the row's own id;
// the reference kernel's own terms are the first four words of one.

enum Tag : u32 {
  T_BVAR = 0,   // a = index (saturating)
  T_SORT,       // a = level id
  T_CONST,      // a = name id, (b, c) = pointer to level list [n, l1..ln]
  T_APP,        // a = function, b = argument (and c of a row of the export is the reader's)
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
static const u32 F_X = 1u << 7;        // tag-specific
static const u32 F_COPY = 1u << 8;     // Row::rep is the row's first copy (rows of the export only)
// Local stores keep the loose bound variable range above bit 8.
static const u32 LBR_SHIFT = 8;
static const u32 LBR_SAT = 0xFFFFFFu;  // saturating
// Rows of the export keep there which loose bound variables the row reads:
// bit i for variable i below 22, and bit 22 if Row::hi is not 0, which has a
// bit for each of the next 31. All of them exact, but for a row with HI_MORE:
// it reads, or may read, variables beyond, and may not read the last of the 31.
// A clear bit always means "not read"; no bit at all means a closed term.
static const u32 SUP_SHIFT = 9;
static const u32 SUP_BITS = 22;
static const u32 SUP_OVF = 1u << 22;
static const u32 HI_MORE = 1u << 31;
static const u32 SUP_KNOWN = SUP_BITS + 31;   // variables below this have a bit

struct Node {
  u32 w, a, b, c;
};

// Two rows are copies of each other if they are the same term up to the
// numbering of their loose variables, binder names aside: what the one reads
// stands, in order, where the other has what it reads. Lean exports the same
// term again for every depth it occurs at, so that half of all rows are copies.
// What is known of a row for some values of its variables holds for its copies.
struct Row {
  u32 w, a, b, c;
  u32 hi;
  u32 rep;        // F_COPY: the first copy; otherwise the reader's concern
  // The reader may be putting a link into `c` of an application meanwhile.
  operator Node() const { return Node{w, a, b, __atomic_load_n(&c, __ATOMIC_RELAXED)}; }
};
static_assert(sizeof(Row) == 24, "rows are packed");

FORCE_INLINE u32 node_tag(u32 w) { return w & 15u; }
FORCE_INLINE u32 node_lbr(u32 w) { return w >> LBR_SHIFT; }
FORCE_INLINE u32 node_sup(u32 w) { return w >> SUP_SHIFT; }
template <class N> FORCE_INLINE u64 node_u64(const N& n) { return (u64)n.a | ((u64)n.b << 32); }
template <class N> FORCE_INLINE const void* node_ptr(const N& n) { return (const void*)(uintptr_t)node_u64(n); }
inline constexpr u32 NO_LEVELS[1] = {0};   // the list of a constant without any
template <class N> FORCE_INLINE const u32* const_levels(const N& n) {
  return (const u32*)(uintptr_t)((u64)n.b | ((u64)n.c << 32));
}
template <class N> FORCE_INLINE u32 binder_name(const N& n) { return n.c & 0x3FFFFFFFu; }
template <class N> FORCE_INLINE u32 binder_info(const N& n) { return n.c >> 30; }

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

// Format 3.1 does not state what Lean 4.37 works out where it needs it: a
// projection wants a one-constructor type, eta a non-recursive structure
// without indices. Noted on each stored type once, for the kernels to read.
inline void derive_classic_flags(Decl& d) {
  if (d.kind != DK_INDUCT) return;
  const u32* ctors = d.ext + 1 + d.ext[0];
  d.flags &= (u8)(IF_REC | IF_REFLEXIVE);
  if (ctors[0] == 1) {
    d.flags |= IF_PROJECTIONS;
    if (d.n2 == 0 && !(d.flags & IF_REC)) d.flags |= IF_ETA;
  }
}

enum TaskKind : u8 { TK_DECL = 0, TK_INDUCT = 1 };
struct Task {
  u32 first;         // first declaration id
  u32 ntypes;        // TK_INDUCT: the record's types, then its ctors, then its recs
  u32 nctors;
  u32 nrecs;
  u32 rows_end;      // expressions the file defines before this record
  u8 kind;
  u8 careful = 0;    // set by file_order_is_replayable: only the reference kernel may check it
  u8 large = 0;      // for check.cpp, which shares out the records
  u8 begun = 0;
  u8 early = 0;      // accepted before the whole file was read (check.cpp)
};

// In Store::crefs, in place of a name: the row is a literal of this kind.
static const u32 CREF_BYTES = 0xFFFFFFFCu;
static const u32 CREF_NAT = 0xFFFFFFFDu;
static const u32 CREF_STR = 0xFFFFFFFEu;

// ---------------------------------------------------------------------------
// The store.

// A row is known by its place, in units of 8 bytes: that is three times its
// number in the file. So an access needs no arithmetic but what an address can
// do by itself, and nothing has to wait for a multiplication. Rows, declarations
// and the kernels only have places; what goes by the order of the file has
// numbers (Task::rows_end, Store::nnodes, lets, crefs).
static_assert(sizeof(Row) == 24);
FORCE_INLINE u32 row_at(u32 number) { return number * 3; }
FORCE_INLINE u32 row_number(u32 row) { return row / 3; }
static const u32 ROWS_MAX = 0x7FFFFFFFu / 3 - 1;   // the reader takes places for signed numbers
#ifdef PLU_DEBUG
bool is_row(size_t row);   // does a row begin there?
#endif
struct Rows {
  Row* p = nullptr;
  FORCE_INLINE Row& operator[](size_t row) const {
    DCHECK(is_row(row));
    return *(Row*)((char*)p + 8 * row);
  }
  // This one will be read, if it is one.
  FORCE_INLINE void fetch(size_t row) const { __builtin_prefetch((char*)p + 8 * row); }
};

// Store::level_flags. While the file is read, LV_READY says that LV_PARAM is known.
static const u8 LV_PARAM = 1, LV_READY = 2;

struct Store {
  Rows nodes;
  u32 nnodes = 0;
  u32 node_cap = 0;
  NameEnt* names = nullptr;
  u32 nnames = 0;       // including the anonymous name 0
  u32 name_cap = 0;
  LevelEnt* levels = nullptr;
  u32 nlevels = 0;      // including level 0 (zero)
  u32 level_cap = 0;
  u8* level_flags = nullptr;   // per level: LV_*
  Decl* decls = nullptr;
  u32 ndecls = 0;
  Task* tasks = nullptr;
  u32 ntasks = 0;
  bool bare_blocks = false;   // are there blocks without recursors? (implicit.cpp)
  std::atomic<bool> has_quot{false};   // is there a safe quotient constant?
  u32 decl_cap = 0;     // no more declarations than this can come
  u32* decl_of_name = nullptr; // name id -> declaration id, or NONE
  // The same, also while the file is read and others are added.
  FORCE_INLINE u32 decl_at(u32 name) const { return __atomic_load_n(&decl_of_name[name], __ATOMIC_ACQUIRE); }
  int format = 32;      // 31: export format 3.1 (Lean 4.37 rules); 32: format 3.2 (4.38)
  bool dup_names = false;
  // Name index: from prefix and component to id. A place in use has the upper
  // half of the hash and the id + 1.
  u64* name_index = nullptr;
  u32 name_index_mask = 0;
  u64* lets = nullptr;  // (expression id << 32) | binder name, sorted
  u32 nlets = 0;
  u64* crefs = nullptr; // (expression id << 32) | name or CREF_*, sorted: constant and literal rows
  u64 ncrefs = 0;
  u64 file_size = 0;
  u64 nlines = 0;
};

extern Store G;

// An export that has to come from a disk is checked while it is read. This is
// what the reader's threads do when nothing is there yet for them to parse.
// Meanwhile the store is not finished, but the first records are in their
// places, with everything that they are made of, and G.decl_of_name has their
// names. All that says how much there is of something, says how much there can
// be; and the well-known names are not known until somebody asks for them.
struct Meanwhile {
  // Run f(arg, t) for all t below n, each in a thread with a stack deep enough.
  void (*run)(u32 n, void (*f)(void* arg, u32 t), void* arg) = nullptr;
  // Do a little of it. So many records are there, and so many chunks of the file
  // nobody has begun to parse. False: there is nothing to do.
  bool (*step)(u32 thread, u32 records, u64 chunks_left) = nullptr;
};
// Where the time went with a large file: main tells it in one line. The times
// are now_seconds(); waiting and parsing are added up over all threads.
const u64 LARGE_FILE = (u64)32 << 20;
const u64 HUGE_FILE = 1000000000;   // here a millisecond doesn't matter
// What Linux has counted for the whole machine, and this program's CPU time.
struct MemoryCounts {
  u64 given = 0, refused = 0;   // large pages
  u64 searches = 0;             // a thread had to put one together, or tried
  u64 reclaims = 0;             // a thread had to make room first
  double user = 0, system = 0;
};
MemoryCounts memory_counts();
u64 memory_free();              // in bytes

struct Times {
  u64 bytes = 0;
  bool from_disk = false;
  double last_chunk = 0, read = 0;      // the last chunk was in memory, all rows were there
  double went_on = 0;                   // the first worker began with the records that were left
  double disk = 0, room = 0;            // waited for the disk to deliver, for a place to read to
  double parse = 0;                     // parsed
  double lone = 0, clock = 0;           // lone_read and clock_rate while all threads were at work
  u64 early = 0;                        // records accepted while the file was read
  MemoryCounts at_first, when_read;
  u64 free_at_first = 0;
  long ready_at_first = -1;             // large_pages_ready
  u32 there = 0, looks = 0;             // so many of the places looked at in the file were in memory
  u64 rows = 0, rows_large = 0;         // bytes for rows, and how many of them are on large pages
  char large_where[33] = "";            // the same for each of 32 parts: 0 none, 9 all
  // The longest stretches of rows on large pages and on small ones: where they begin, and bytes.
  struct Stretch { u64 at = 0, bytes = 0; } on_large, on_small;
};
extern Times g_times;

// Look for the well-known names among those that are there. One that the file
// has not given yet, or never does, gets an id that is no name of the file's.
void find_wellknown_names();

// x if the word w has the flag, or else 0. What either way may need is read
// before: then compilers choose without a branch, and nobody can foretell which
// rows are copies or mention a parameter.
FORCE_INLINE u32 if_flag(u32 w, u32 flag, u32 x) { return w & flag ? x : 0; }

FORCE_INLINE size_t first_copy(size_t row, const Row& n) {
  const size_t rep = __atomic_load_n(&n.rep, __ATOMIC_RELAXED);   // in a row that is no copy the reader may be writing it
  const size_t first = n.w & F_COPY ? rep : row;
  DCHECK(__atomic_load_n(&G.nodes[first].w, __ATOMIC_RELAXED) & F_READY);
  return first;
}
FORCE_INLINE u32 first_copy(u32 row) { return first_copy(row, G.nodes[row]); }

// Result of reading: 0 ok, EXIT_REJECT for a malformed export.
int read_export(const char* path, int threads, bool verbose, const Meanwhile* meanwhile = nullptr);
// For tests: two numbers for all that is in the store, however it came there.
// The second is about which rows are copies of each other.
void store_digest(u64 out[2]);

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
