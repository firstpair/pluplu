// The fast kernel: a checker of terms by their values.
//
// It checks definitions, theorems, opaque constants and axioms, and it can
// only say "accepted". Whatever it cannot accept, for any reason, goes to the
// reference kernel, which alone decides rejections. It takes every safe
// declaration of the file for given but the one it checks; that this is not
// circular is settled before it starts (order.h).
//
// A value is a term of the export with values put in for its loose variables:
// evaluation puts arguments into functions and takes fields of constructor
// applications, and unfolds nothing. Applications are flat, functions and
// function types are closures over the export's own rows, and every value is
// interned, so equal values have equal ids and what is known about a value
// (its type, its weak head normal forms, its unfolding) sits in its record.
//
// Terms are checked as the file has them, row by row; the type of a row is a
// value. The value of an argument is made only if a later type mentions it, so
// most of a proof is checked and never evaluated.
//
// While a row is evaluated or typed its loose variables are a frame, a plain
// run of values: variable i is top[i], and going under a binder puts one more
// value in front. Applications keep their arguments last first, so the
// arguments of a call are the frame for the body of what is called.
//
// A row has been met before if the variables that it reads have the values
// they had then, whatever the rest of the frame holds. That is the key of
// every cache, and a closure keeps these values and no others.
//
// Values that mention a local are of use for a declaration or a few, the
// others for as long as there is room. The two kinds live in stores of their
// own, told apart by a bit of the id.
//
// An opened binder is a local named by its type and by how many binders of
// that same type were open before it. So the same term under the same types
// is the same value wherever it is met, and what was found out about it
// holds there too: a fact about a value depends on nothing but the value.
//
// This header and the files fast_eval, fast_tc, fast_whnf and closed.cpp are
// compiled twice: see fast_wide.cpp. What both copies share is in kernel.h.
#pragma once
#include "kernel.h"
#include "level.h"
#include "wk.h"
#include "prelude.h"
#include "probe.h"
#include "vec.h"

typedef u32 V;      // a value: where its record begins, in units of 8 bytes; 0 is none

static FORCE_INLINE u32 row_tag(size_t row) { return G.nodes[row].w & 15u; }
static const u64 NAT_MAX_SIZE = 128ull * 1024 * 1024;   // LEAN_NAT_MAX_SIZE's default
// Fields a stored declaration claims are not trusted before its own check
// has passed: a count beyond this is given up rather than followed.
static const u32 MAX_FIELDS = 1u << 20;

enum : u32 {
  V_NONE = 0,
  V_PH,       // the placeholder: stands for a variable that nothing reads
  V_SORT,     // a = level
  V_CONST,    // a = name, b = level list, then what const_info says
  V_APP,      // a = head (never an application nor a function), then the arguments, last first
  V_PROJ,     // a = structure name, b = structure; the field is above VSUB_SHIFT
  V_LAM,      // a = the row of the function, then the values that it reads
  V_PI,       // the same for a function type
  V_PILAM,    // a = the row of a function: the type of that function
  V_NAT,      // (a, b) = value below 2^64; VF_BIG: a = index of a big number
  V_STR,      // a = index of the literal
  V_BYTES,    // a = index of the literal
  V_LOCAL,    // a = how many binders of this type were open, b = type
  V_RUN,      // a = a row, then the values that it reads: holds what is known of that row there
};
static const u32 VF_BIG = 1u << 4;
// What a term with this head may do. An application has the flags of its head,
// so that one word tells what need not be tried.
static const u32 VF_CORE = 1u << 4;     // whnf_core may reduce it: a projection, a recursor
static const u32 VF_DELTA = 1u << 5;    // it unfolds
static const u32 VF_NAT = 1u << 6;      // a function on numbers with a native version
static const u32 VF_FORMER = 1u << 7;   // an inductive type: equal just if the arguments are
static const u32 VF_HEAD = VF_CORE | VF_DELTA | VF_NAT | VF_FORMER;
// Above the flags: how many arguments, which field, which universe substitution.
static const u32 VSUB_SHIFT = 8;
static const u32 VSUB_MAX = 0xFFFFFFu;

static const u32 ID_BITS = 27;
static const u32 ID_MASK = (1u << ID_BITS) - 1;
static const V OPEN = 1u << (ID_BITS - 1);   // the bit of the ids of values that mention a local
static const V PH = 4;                       // the placeholder's id
// Values are collected and copied by the block: so many cells behind a frame or a
// run of arguments can be read.
static const u32 SPARE = vec::BLOCK;
// With a value's type goes what else is known about it: that the term it is
// has been checked; whether it is a proof; whether, being a type, it is a
// proposition.
static const u32 TY_CHECKED = 1u << 31, TY_PROOF = 1u << 30, TY_DATA = 1u << 29, TY_PROP = 1u << 28,
                 TY_TYPE = 1u << 27;

// A value's record: a head of 24 bytes, then what the value is made of.
// 0 is "not known" for all that is remembered.
struct Val {
  u32 w;        // tag, flags, and above VSUB_SHIFT what the tag says
  u32 ty;       // its type, and the marks TY_..
  union {
    u32 core;   // weak head normal form without unfolding
    u32 dom;    // V_LAM, V_PI, V_PILAM: the type of the bound variable
    u32 decl;   // V_CONST: declaration + 1
  };
  union {
    u32 corec;  // the same as core, structures of projections reduced without unfolding
    u32 sub;    // V_CONST: the substitution its levels are for the declaration, + 1
    u32 pass;   // V_LAM: target of a call that drops its second argument, PH if none
  };
  union {
    u32 whnf;
    u32 cod;    // V_LAM, V_PI, V_PILAM: what inst gives, if it is the same for every argument
  };
  union {
    u32 unf;    // what it unfolds to
    u32 done;   // V_PILAM: 1: the function has been checked
  };
  u32 a, b;     // the first two words of what it is made of
};
static_assert(sizeof(Val) == 32, "a record's head and first word");

// The fast kernel gives the declaration up.
[[noreturn]] NOINLINE void fast_fail(const char* why) noexcept;

// Open-addressing set of ids with their hashes; id 0 is "empty".
struct HTab {
  struct Slot { u32 h; u32 id; };
  Slot* t = nullptr;
  u32 mask = 0;
  u32 count = 0;
  u32 base_cap = 0;
  void init(u32 cap_pow2);
  void clear();     // back to the first size when it has grown much
  NOINLINE void grow();
  FORCE_INLINE void added() {
    if (UNLIKELY((u64)(++count) * 2 > (u64)mask)) grow();
  }
};

// One of the two stores of values. A slot of the table is an id with some more
// bits of its hash above ID_BITS; 0 is free.
// Where values are found. A value is mostly looked for soon after the newest
// of the values that it is made of was made or found. So every 32 units of the
// store have a line of places, for the first values whose newest part lies
// there: it is in the cache when that part is. When it is full it leads to a
// block of more lines, one of which the hash tells; that becomes larger when
// one of them is full. Values that are made of no others are in the table of
// the tier.
struct alignas(64) NearLine {
  static const u32 PLACES = 12;
  u8 tag[PLACES];      // bits of the hash
  u32 n;               // places in use; above bit 4 the block: log2 of its lines, above bit 9 its first
  u32 id[PLACES];      // the value
};
static_assert(sizeof(NearLine) == 64);
static const u32 LINE_SHIFT = 5;
static const u32 BLOCK_LINES = 1u << 21;   // in all blocks of a tier, at most
static const u32 BLOCK_BITS = 18;          // the largest one has two to the power of this many

struct Tier {
  u32* tab = nullptr;
  u32 shift = 0, mask = 0, base_bits = 0;
  u32 count = 0, grow_at = 0;   // of the table
  u32 made = 0;                 // values in all
  NearLine* blocks = nullptr;
  u32 nblocks = 0;              // lines in use there
  u32 first = 0, n = 0;   // units in use: first..n
  u32 lim = 0, end = 0;   // the memory is there up to lim, and may grow to end
  u32 used() const { return n - first; }
};

enum : int { Q_FALSE = 0, Q_TRUE = 1, Q_UNDEF = 2 };

struct FK final : FastKernel {
  static FORCE_INLINE u64 nat_size_in_bytes(const BN* b) { return (u64)(b->n ? b->n : 1) * 8; }
  // ---- values, in reserved address space: a record never moves
  char* mem = nullptr;
  NearLine* near_lines = nullptr;   // by id >> LINE_SHIFT
  Tier tier[2];               // closed, open
  bool modest = false;        // a small file: no large pages yet
  V* fsp = nullptr;           // the stack of frames grows down: the lowest cell in use
  V* fbase = nullptr;
  V* fend = nullptr;
  const char* stack_limit = nullptr;
  // ---- universe levels
  Arena arena{(size_t)1 << 18};
  Names names;
  Levels L;
  Vec<u32> LP;                // level lists: LP[off] = n, then n levels
  HTab lt;
  struct Sub { const u32* names; u32 n; u32 list; };
  Vec<Sub> subs;              // subs[0]: no parameters
  HTab subt;
  Vec<Lv> canon;              // the parameters every declaration's own are renamed to
  // The caches have one place for each key, and what comes last stays. This is
  // how many places they have, as powers of two: small ones find nearly as much
  // as large ones, and more of what is in use stays in the processor's caches.
  struct Places { u32 shut, loose, level, list, constant, equal; };
  Places full{13, 12, 12, 11, 12, 13};
  Places drop{};                           // how many of the hash's 64 bits are not used
  static FORCE_INLINE u64 spot(u64 key, u32 drop) { return (key * 0x9E3779B97F4A7C15ull) >> drop; }
  struct LvSlot { u32 gid, sub, lv, used; };
  LvSlot* lvc = nullptr;      // (export level, substitution) -> level
  // A constant's row, the first of its copies, under a substitution: its value.
  // Nothing is asked for as often, and three times of four it is here. If not,
  // its list of levels under the substitution, and then the value of the
  // constant with that list. The reader keeps equal lists once, so that the
  // address tells which. An application is typed and evaluated without a look at
  // the record of its head: with the head's value, above ID_BITS, are the flags that
  // the application takes from it, and its type is there too, if somebody has asked.
  struct NamedSlot { u64 key; u32 val, typ; };
  static const u32 HEAD_SHIFT = ID_BITS - 4;
  static_assert(VF_HEAD << HEAD_SHIFT == 0xFu << ID_BITS);
  struct ListSlot { const u32* gl; u32 sub, list; };
  struct ConstSlot { u64 key; u32 val, pad; };
  NamedSlot* named = nullptr;
  ListSlot* llc = nullptr;
  ConstSlot* cvc = nullptr;
  // The key of a row under a substitution, in all of these.
  static FORCE_INLINE u64 under(size_t row, u32 sub) { return (u64)row << 32 | sub; }
  FORCE_INLINE NamedSlot& named_place(u64 key) const { return named[spot(key, drop.constant)]; }
  FORCE_INLINE ListSlot& list_place(const u32* gl, u32 sub) const {
    return llc[spot((u64)(uintptr_t)gl ^ (u64)sub << 40, drop.list)];
  }
  FORCE_INLINE ConstSlot& const_place(u64 key) const { return cvc[spot(key, drop.constant)]; }
  // ---- literals
  Vec<const BN*> bigs;
  Vec<const Str*> strs;
  HTab bigt, strt;
  // ---- caches: a row and the values that it reads -> its value and its type,
  // each 0 if not known. With the type goes UNCHECKED if the row has only been
  // typed, with the value PART if it does not show all of the row (see left_out).
  static const u32 UNCHECKED = 1u << 31, PART = 1u << 31;
  struct Shut { u64 key; u32 val, typ; };                      // rows without loose variables
  struct alignas(64) Loose { u32 key[14], val, typ; };     // up to twelve values, first copy, substitution;
  static const u32 KEY_VALUES = 12;                        // rows that read more: V_RUN
  Shut* shut = nullptr;
  Loose* loose = nullptr;
  u32 loose_mask = 0;         // picks an entry's distance in bytes from a hash
  FORCE_INLINE Loose& loose_place(const vec::Key& key) const {
    return *(Loose*)((char*)loose + (vec::place(key) & loose_mask));
  }
  static FORCE_INLINE void put_val(Loose* e, u32 val) { vec::put_own((u32*)e, 14, val); }
  static FORCE_INLINE void put_typ(Loose* e, u32 typ) { vec::put_own((u32*)e, 15, typ); }
  // ---- which variables a row reads, where its own word does not say
  // Bit i of m[k] is for variable 63 k + i. Bit 63 says that there are others
  // further on: in the next mask, or in `fars` from `far` on. If `far` is NONE,
  // what the row reads is not known yet, for a part of it goes beyond the masks.
  static const u32 RD_MASKS = 4;
  static const u32 RD_LISTED = 63 * RD_MASKS;   // variables from here on are listed
  static const u32 RD_MOST = 1u << 13;          // rows
  static const u64 RD_MORE = 1ull << 63;
  struct RdSlot { u64 m[RD_MASKS]; u32 row, far; };
  RdSlot* rds = nullptr;
  u32 rd_mask = 0, rd_count = 0;
  u32 rd_depth = 0;
  Vec<u32> fars;              // [n, the variables from RD_LISTED on that a row reads, in order]
  Vec<u32> far_stk, far_part, far_both;   // for finding them out
  GenMap wide_seen;           // delay storing a wide frame until its row recurs
  GenMap widths;              // exact loose variable ranges past the reader's mask
  // ---- conversion
  // Pairs found equal. The last ones, in a small table; and for a declaration
  // that takes very many steps all of them, those of closed values apart: terms
  // that share much would be compared again and again.
  u64* eq_last = nullptr;
  static const u64 EQ_ALL = 1u << 17;   // steps
  GenMap eq_yes[2];
  GenMap eq_no;               // same-head pairs whose arguments differ: per declaration
  GenMap eq_out;              // ... whose comparison ran out, and the budget it had: likewise
  GenMap unit_like[2];
  GenMap c_major;             // recursor name -> inductive type of its major premise
  bool eager_reduce = false;
  // ---- open binders
  Vec<V> open_ty;             // the types of the locals in scope
  GenMap lcount;              // type -> how many locals of it are open
  V sized_list = 0;           // last list seen all the way to nil
  u64 list_size = 0;
  // ---- scratch
  Vec<u32> stk;               // used as a stack
  V wkv[WKI_COUNT];           // constants without levels, made once a session
  // Where a closure is put together before it is looked up. Not on the stack:
  // it would lie there once for every level of a deep recursion.
  alignas(64) u32 gathered[64 + 2 * SPARE];
  u32 tasks_seen = 0;         // the last record that this session has looked at, plus one
  u64 steps_in_all() const { return step_limit < first_try ? step_limit : first_try; }
  u64 step_stop = 0;          // where the comparison in progress stops, as far as it is a guess
  u64 step_hard = 0;          // where a reduction is broken off: steps_in_all() unless on a budget
  bool probing = false;
  // Where a reduction goes that has gone on far beyond its budget. A comparison
  // whose budget is used up just answers "not equal", and whoever set the
  // budget knows better than to believe it.
  Escape* run_out = nullptr;
  bool cut = false;           // the guess in progress is known to need more than it has
  ProbeBudget probe;
  u32 closed_limit = 0;       // at a declaration boundary past this many units of closed values all is
  u32 open_limit = 0;         // dropped, past this many of open ones those
  u32 large = 0;              // a store of more units than this gives its memory back then
  FastStats st;

  void init() override;
  void start_over() override;
  COUNTING(const u32* last_lps = nullptr;)   // the parameters of the declaration that is checked
  void reset_open();
  void reset_session();
  void set_places(u32 most);
  void full_caches();
  void clear_open_caches();
  void clear_closed_caches();
  void stores(std::vector<Range>& all) const override;
  FastStats totals() const override {
    FastStats t = st;
    t.values += tier[0].made + tier[1].made;
    t.opens += tier[1].made;
    t.units += tier[0].used() + tier[1].used();
    return t;
  }
  bool check_decl(const Decl* d) override;
  u32 check_block(u32 task, bool early) override;

  // ---- values (fast_eval.cpp)
  // The checking build looks at every number before it is used: is it one of a
  // value, and of the kind that the use supposes? What is wrong there mostly does
  // no harm, and shows only once in a while.
  bool is_id(V v) const {
    const Tier& T = tier[is_open(v)];
    return v == PH || (v >= T.first && v <= T.n);
  }
  FORCE_INLINE Val& at(V v) const {
    DCHECK(is_id(v));
    return *(Val*)(mem + (size_t)v * 8);
  }
  FORCE_INLINE u32 tag(V v) const { return at(v).w & 15u; }
  FORCE_INLINE static bool is_open(V v) { return v & OPEN; }
  FORCE_INLINE bool is_const(V v, u32 name) const { return tag(v) == V_CONST && at(v).a == name; }
  FORCE_INLINE bool is_const0(V v, u32 name) const {   // without universe levels
    return tag(v) == V_CONST && at(v).a == name && at(v).b == 0;
  }
  FORCE_INLINE bool is_pi(V v) const { u32 t = tag(v); return t == V_PI || t == V_PILAM; }
  FORCE_INLINE V head(V v) const { return tag(v) == V_APP ? at(v).a : v; }
  FORCE_INLINE u32 nargs(V v) const { return tag(v) == V_APP ? at(v).w >> VSUB_SHIFT : 0; }
  // What follows the first word: an application's arguments, last first, or
  // what a closure keeps.
  FORCE_INLINE const V* rest(V v) const { return (const V*)(mem + (size_t)v * 8 + 28); }
  FORCE_INLINE V arg(V v, u32 i) const {
    DCHECK(i < nargs(v));
    return rest(v)[(at(v).w >> VSUB_SHIFT) - 1 - i];
  }
  // Of a constant: its levels [n, l1..ln], what const_info says, its declaration.
  FORCE_INLINE const u32* lvls(V c) const {
    DCHECK(tag(c) == V_CONST);
    return LP.d + at(c).b;
  }
  FORCE_INLINE u64 info(V c) const {
    DCHECK(tag(c) == V_CONST);
    return load64(rest(c) + 1);
  }
  FORCE_INLINE const Decl* decl_of(V c) const {
    DCHECK(tag(c) == V_CONST);
    u32 di = at(c).decl;
    return di ? &G.decls[di - 1] : nullptr;
  }
  // What is known of a closed value must not mention a local: it would
  // outlive it.
  FORCE_INLINE V keep(V of, V known) const {
    if (UNLIKELY(known & ~of & OPEN)) fast_fail("a closed value led to an open one");
    return known;
  }

  // The value with the first word w whose record goes on with k words of 8
  // bytes at q (see vec::AT_ONCE: four can be read, and there are zeros behind).
  // `newest` is the greatest id among the values that it is made of, or 0:
  // open values have greater ids than closed ones.
  V intern(u32 w, const u64* q, u32 k, V newest);
  V intern_here(u32 w, const u64* q, u32 k, V newest);
  V intern_far(Tier& T, u32 h, u32 w, const u64* q, u32 k);
  V intern_block(Tier& T, NearLine& L, u32 h, u32 w, const u64* q, u32 k);
  V find_near(const NearLine& L, u32 h, u32 w, const u64* q, u32 k) const;
  static void put_near(NearLine& L, u32 h, V id);
#if VEC_WIDE
  // The same for a content of n <= 16 cells in a register.
  V intern_cells(u32 w, __m512i r, u32 n, V newest);
  NOINLINE V intern_cells_block(NearLine& L, u32 h, u32 w, __m512i r, u32 n, V newest);
  NOINLINE V intern_cells_far(u32 w, __m512i r, u32 n, V newest);
  V find_cells(const NearLine& L, u32 h, u32 w, __m512i r, u32 n) const;
  V add_cells(Tier& T, u32 w, __m512i r, u32 n);
  bool is_cells(V id, u32 w, __m512i r, u32 n) const;
  // The first n <= 16 cells of a value's content, and zeros behind them.
  FORCE_INLINE __m512i content(V v, u32 n) const {
    const char* const p = mem + (size_t)v * 8 + 24;
    __m512i r = _mm512_zextsi256_si512(vec::four_words(p));
    if (UNLIKELY(n > 8)) r = _mm512_inserti64x4(r, vec::four_words(p + 32), 1);
    return _mm512_maskz_mov_epi32(vec::first_cells(n), r);
  }
#endif
  bool larger_block(Tier& T, NearLine& L);
  V put_far(Tier& T, u32 place, u32 hbits, V id);
  u32 hash_of(V v);
  static FORCE_INLINE u64 two(u32 a, u32 b) { return (u64)b << 32 | a; }
#if VEC_WIDE
  NOINLINE V intern1(u32 w, u32 a, u32 b, V newest);
#else
  V intern1(u32 w, u32 a, u32 b, V newest) {
    const u64 q[vec::AT_ONCE] = {two(a, b)};
    return intern(w, q, 1, newest);
  }
#endif
  V add_value(Tier& T, u32 w, const u64* q, u32 k);
  // The stores are filled from one end to the other, and are larger than the caches.
  // The processor sees that and asks ahead, but only as far as the next page of 4 KB.
  FORCE_INLINE void ask_for_room(V id) const {
    const size_t next = (size_t)id + soon;
    __builtin_prefetch(mem + next * 8, 1);
    __builtin_prefetch(&near_lines[next >> LINE_SHIFT], 1);
  }
  FORCE_INLINE bool is_value(V id, u32 w, const u64* q, u32 k) const {
    const char* r = mem + (size_t)id * 8;
    if (load32(r) != w) return false;
    if (UNLIKELY(k > vec::AT_ONCE)) return memcmp(r + 24, q, 8 * (size_t)k) == 0;
    return vec::same_words(r + 24, q, k);
  }
  u32 words(V v);
  void more_room(Tier& T, u32 units);
  void large_pages();
  void grow_tab(Tier& T);
  void clear_tier(Tier& T);
  // Levels come in Lean's normal form, so that most that are equal are the same.
  V mk_sort(Lv l) { return intern1(V_SORT, L.normalize(l), 0, 0); }
  FORCE_INLINE V mk_const(u32 name, u32 list) {
    const u64 key = under(name, list);
    const ConstSlot& s = const_place(key);
    if (LIKELY(s.key == key)) return s.val;
    return mk_const_miss(name, list);
  }
  NOINLINE V mk_const_miss(u32 name, u32 list);
  V mk_app(V h, const V* as, u32 n);       // as: the arguments, last first, and SPARE cells that may be read
  V mk_app_value(V h, const V* as, u32 n);
  V mk_app_fwd(V h, const V* as, u32 n);   // first first
  V mk_app1(V h, V a) {
    V as[2 + SPARE];
    vec::put_two(as, a, 0);
    return mk_app(h, as, 1);
  }
  V mk_app2(V h, V a, V b) {
    V as[2 + SPARE];
    vec::put_two(as, b, a);
    return mk_app(h, as, 2);
  }
  // The first word of a closure: t is V_LAM, V_PI, V_PILAM or V_RUN.
  FORCE_INLINE static u32 closure_word(u32 t, u32 row, u64 cx) {
    return t | if_flag(G.nodes[row].w, F_LPARAM, (u32)cx << VSUB_SHIFT);
  }
  NOINLINE V mk_closure(u32 t, u32 row, const V* top, u64 cx);
  V mk_lam(u32 row, const V* top, u64 cx) { return mk_closure(V_LAM, row, top, cx); }
  V mk_proj(u32 sname, u32 idx, V s) {
    if (UNLIKELY(idx > VSUB_MAX)) fast_fail("projection index too large");
    // Of a constructor's application the field itself. Proofs can wait.
    if (tag(s) == V_APP && !(at(s).w & VF_HEAD) && tag(at(s).a) == V_CONST && (info(at(s).a) & CI_DATA)) {
      V r;
      if (reduce_proj_core(s, sname, idx, &r)) {
        left_out++;
        return r;
      }
    }
    return intern1(V_PROJ | VF_CORE | (idx << VSUB_SHIFT), sname, s, s);
  }
  // Native functions; a constant that is one has it above VSUB_SHIFT.
  enum Op : u32 { OP_NONE = 0, OP_ADD, OP_SUB, OP_MUL, OP_POW, OP_GCD, OP_MOD, OP_DIV, OP_BEQ, OP_BLE,
                  OP_LAND, OP_LOR, OP_XOR, OP_SHL, OP_SHR, OP_SUCC, OP_SIZE, OP_GET };
  u32 field(V v) const { return at(v).w >> VSUB_SHIFT; }
  // Open in any case.
  V mk_local(u32 k, V ty) { return intern1(V_LOCAL, k, ty, ty > OPEN ? ty : tier[1].first); }
  V mk_nat(u64 v) { return intern1(V_NAT, (u32)v, (u32)(v >> 32), 0); }
  V mk_nat_bn(const BN* b);                // b must outlive the session
  V mk_lit(u32 t, const Str* s);
  bool nat_small(V v) const {
    DCHECK(tag(v) == V_NAT);
    return !(at(v).w & VF_BIG);
  }
  u64 nat_u64(V v) const {
    DCHECK(nat_small(v));
    return (u64)at(v).a | ((u64)at(v).b << 32);
  }
  const BN* nat_bn(V v);                   // as a big number, in the arena when small
  const Str* lit(V v) const {
    DCHECK(tag(v) == V_STR || tag(v) == V_BYTES);
    return strs[at(v).a];
  }
  V wk(u32 which, u32 name) {
    if (UNLIKELY(!wkv[which])) wkv[which] = mk_const(name, 0);
    return wkv[which];
  }

  u32 mk_levels(const Lv* ls, u32 n);
  u32 mk_sub(const u32* pnames, u32 n, u32 list);
  u32 sub_of(V c);                         // a constant's levels for its declaration's parameters
  Lv lvl(u32 gid, u32 sub);
  FORCE_INLINE u32 lvl_list(const u32* gl, u32 sub) {
    if (gl == NO_LEVELS) return 0;
    const ListSlot& s = list_place(gl, sub);
    if (LIKELY(s.gl == gl && s.sub == sub)) return s.list;
    return lvl_list_miss(gl, sub);
  }
  u32 lvl_list_miss(const u32* gl, u32 sub);

  // ---- frames. With one goes cx: the universe substitution, and above bit 32
  // how many cells the frame has.
  static const u64 CELL = (u64)1 << 32;
  FORCE_INLINE void need_cells(u64 k) const {
    if (UNLIKELY(k > (u64)(fsp - fbase))) fast_fail("too many variables");
  }
  // The frame `top` with room for `more` cells in front, in place if nothing
  // is in the way. Who calls takes the cells back by setting fsp to what it was.
  // What is written there goes by vec::put_front and vec::put_at.
  NOINLINE V* grow_frame(const V* top, u64 cx, u32 more);
  // The frame of a closure, likewise.
  V* open_frame(V v, u32 more, u64* cx);
  // The frame of a function that reads nothing but its k arguments. They lie as a
  // frame does, and are one where they are unless frames are to be in blocks. Here
  // too it is for the caller to set fsp back.
  FORCE_INLINE const V* args_frame(const V* as, u32 k) {
    return vec::IN_BLOCKS ? grow_frame(as, k * CELL, 0) : as;
  }
  // For rows that read nothing.
  const V* no_frame() const { return fend; }

  // ---- which variables a row reads. Bit i: variable i; bit 63: also some
  // from the 63rd on, for which see wide_reads.
  FORCE_INLINE static bool reads0(size_t row) { return node_sup(G.nodes[row].w) & 1u; }
  // The row's own word shows that it has no loose variable. One that has none
  // may not show it, if there are very many binders in it.
  FORCE_INLINE static bool closed_row(size_t row) { return G.nodes[row].w < (1u << SUP_SHIFT); }
  FORCE_INLINE u64 reads(u32 row) {
    const Row& n = G.nodes[row];
    const u32 m = node_sup(n.w);
    if (LIKELY(!(m & SUP_OVF))) return m;
    if (LIKELY(!(n.hi & HI_MORE))) return (m & (SUP_OVF - 1)) | (u64)n.hi << SUP_BITS;
    return reads_far(row);
  }
  NOINLINE u64 reads_far(u32 row);
  NOINLINE u32 frame_width(u32 row);
  bool seen_wide(u32 row, bool value) {
    bool seen;
    *wide_seen.slot((u64)row * 2 + value, &seen) = 1;
    return seen;
  }
  // For the type, value or rule of a declaration, which the file does not
  // promise to be closed.
  FORCE_INLINE void need_closed(u32 row) {
    if (UNLIKELY(!closed_row(row)) && reads(row) != 0) fast_fail("loose bound variable");
  }
  NOINLINE const RdSlot* wide_masks(u32 row);
  NOINLINE const RdSlot* wide_reads(u32 row);
  RdSlot* find_wide(u32 row) const;
  const RdSlot* put_wide(const RdSlot& s);
  void forget_reads();
  const u32* far_list(const RdSlot& s) const {
    static const u32 none[1] = {0};
    return s.m[RD_MASKS - 1] & RD_MORE ? fars.d + s.far : none;
  }

  // ---- evaluation (fast_eval.cpp)
  // A row's value does not always show all of the row. A function that is
  // given its arguments drops the types of its binders and what it does not
  // use, a let likewise, a field of a constructor's application the other
  // fields. That a value is well typed then says nothing about the row. Each
  // time something is dropped this goes up: a value shows all of its row if
  // the count is the same before and after the row's evaluation.
  u64 left_out = 0;
  FORCE_INLINE V eval(size_t row, const V* top, u64 cx) {
    const Row& n = G.nodes[row];
    const u32 w = n.w;
    if ((w & 15u) == T_BVAR) {
      DCHECK(n.a < (cx >> 32) && top[n.a] > PH);
      return top[n.a];
    }
    if (w < (1u << SUP_SHIFT)) {
      if ((w & 15u) == T_CONST) return eval_const(row, n, cx);
      return eval_closed(row, if_flag(w, F_LPARAM, (u32)cx));
    }
    return eval_open(row, top, cx);
  }
  // The argument of the application x. The row of its function is asked for early if
  // there is something to do meanwhile.
  FORCE_INLINE V eval_arg(const Row& x, const V* top, u64 cx) {
    const size_t r = x.b;
    const Row& n = G.nodes[r];
    if ((n.w & 15u) == T_BVAR) return top[n.a];
    G.nodes.fetch(x.a);
    return eval(r, top, cx);
  }
  // The same where the value is probably v.
  FORCE_INLINE V eval_as(size_t row, const V* top, u64 cx, V v) {
    const Row& n = G.nodes[row];
    const u32 w = n.w, t = w & 15u;
    if (t == T_BVAR) return top[n.a];
    if (w < (1u << SUP_SHIFT)) {
      if (t == T_CONST) return eval_const(row, n, cx);
      return eval_closed(row, if_flag(w, F_LPARAM, (u32)cx));
    }
    if (t == T_LAM || t == T_PI) return mk_closure(t == T_LAM ? V_LAM : V_PI, row, top, cx);
    return cached_value<true>(row, top, cx, v);
  }
  // The same by a call. eval takes a few hundred bytes wherever it is, which is
  // good for the few places that run all the time. All others share this copy:
  // theirs would have left the instruction cache when they are needed again.
  NOINLINE V value(u32 row, const V* top, u64 cx);
  FORCE_INLINE V eval_const(size_t row, const Row& n, u64 cx) {
    DCHECK(!(n.w & F_COPY));   // no closed row is
    const u64 key = under(row, if_flag(n.w, F_LPARAM, (u32)cx));
    const NamedSlot& s = named_place(key);
    if (LIKELY(s.key == key)) return s.val & ID_MASK;
    return eval_const_miss((u32)(key >> 32), (u32)key);
  }
  // The type of its value. There is nothing else to check.
  FORCE_INLINE V type_const(size_t row, const Row& n, u64 cx) {
    const u64 key = under(row, if_flag(n.w, F_LPARAM, (u32)cx));
    const NamedSlot& s = named_place(key);
    if (LIKELY(s.key == key && s.typ)) return s.typ;
    return type_const_miss((u32)(key >> 32), (u32)key);
  }
  // What a short way calls when it does not suffice is NOINLINE, and is so where
  // it is declared: here, in typing and in conversion. All these call each other,
  // and within a cycle of calls FTLC inlines next to nothing, FORCE_INLINE or
  // not. So the short ways must not be in one.
  NOINLINE V eval_const_miss(u32 row, u32 sub);
  NOINLINE V type_const_miss(u32 row, u32 sub);
  FORCE_INLINE Shut& shut_place(u64 key) const { return shut[spot(key, drop.shut)]; }
  // A value with PART, from one of the caches.
  FORCE_INLINE V known(u32 val) {
    if (UNLIKELY(val & PART)) left_out++;
    return val & ID_MASK;
  }
  // The place, made this key's own.
  FORCE_INLINE Shut& shut_take(u32 row, u32 sub) const {
    const u64 key = under(row, sub);
    Shut& s = shut_place(key);
    if (s.key != key) s = Shut{key, 0, 0};
    return s;
  }
  FORCE_INLINE V eval_closed(size_t row, u32 sub) {
    const u64 key = under(row, sub);
    const Shut& s = shut_place(key);
    if (LIKELY(s.key == key && s.val)) {
      count_hit();
      return known(s.val);
    }
    return eval_closed_miss(row, sub);
  }
  NOINLINE V eval_closed_miss(u32 row, u32 sub);
  V eval_open(size_t row, const V* top, u64 cx);
  NOINLINE V eval_miss(u32 row, const V* top, u64 cx);
  V eval_app(size_t row, const V* top, u64 cx);
  NOINLINE V eval_app_long(u32 row, const V* top, u64 cx);
  NOINLINE V eval_let(u32 row, const V* top, u64 cx);
  // The rows of a declaration lie before its last one, and nobody has read them
  // for a while.
  static FORCE_INLINE void fetch_decl(u32 row) {
    const char* const p = (const char*)&G.nodes[row];
    __builtin_prefetch(p);
    __builtin_prefetch(p - 64);
    __builtin_prefetch(p - 128);
    __builtin_prefetch(p - 192);
  }
  // The type, value or rule of a declaration.
  V eval_decl(u32 row, u32 sub) {
    fetch_decl(row);
    need_closed(row);
    return value(row, no_frame(), sub);
  }
  // Pass n arguments, last first, to the functions that a declaration's row is,
  // one inside the other, for as many as there are; *used says how many.
  NOINLINE V eval_call(u32 row, u32 sub, const V* as, u32 n, u32* used);

  enum Kind { VALUE, TYPE, TYPE_CHECKED };
  template <bool GUESS = false> V cached_value(size_t row, const V* top, u64 cx, V guess = 0);
  NOINLINE V value_miss(u32 row, const V* top, u64 cx, Loose* e);
  NOINLINE V value_miss_as(u32 row, const V* top, u64 cx, Loose* e, V v);
  static const u32 MATCHES = 8;   // open applications within each other or side by side
  u32 matches_left = 0;
  NOINLINE bool app_is(u32 row, const V* top, u64 cx, V v);
#ifdef PLU_DEBUG
  bool is_entry(const Loose& e, u32 row, const V* top, u64 cx);
#endif
  template <Kind K> V cached(size_t row, const V* top, u64 cx, vec::Kept& wait);
  template <Kind K> NOINLINE V cached_miss(u32 row, const V* top, u64 cx, Loose* e, const vec::Kept& wait);
  template <Kind K> NOINLINE V cached_far(u32 row, const V* top, u64 cx);
  template <Kind K> NOINLINE V cached_run(u32 row, const V* top, u64 cx);
  FORCE_INLINE void count_hit() { COUNT(st.hits); }
  template <Kind K> V miss(u32 row, const V* top, u64 cx);
  // What a cache has to say about a result, given left_out from before.
  template <Kind K> FORCE_INLINE u32 mark(u64 before) const {
    return K == VALUE ? (left_out != before ? PART : 0) : K == TYPE ? UNCHECKED : 0;
  }

  bool is_binder(V b) const { return tag(b) == V_LAM || is_pi(b); }
  FORCE_INLINE V dom(V b) {
    DCHECK(is_binder(b));
    return LIKELY(at(b).dom) ? at(b).dom : dom_miss(b);
  }
  V dom_miss(V b);
  FORCE_INLINE u32 body_row(V b) const {
    DCHECK(is_binder(b));
    return G.nodes[at(b).a].b;
  }
  FORCE_INLINE bool body_reads0(V b) const { return reads0(body_row(b)); }
  // What a binder value gives for x: a function's body, a function type's
  // codomain, or for the type of a function the type of its body.
  V inst(V b, V x);

  // ---- reduction (fast_whnf.cpp)
  const Decl* find(u32 name) {
    if (name >= G.nnames) return nullptr;
    u32 di = G.decl_at(name);
    if (di == NONE || UNLIKELY(di - hidden_at < hidden_n)) return nullptr;
    const Decl* d = &G.decls[di];
    return d->safety == SAFE ? d : nullptr;
  }
  const Decl* get(u32 name) {
    const Decl* d = find(name);
    if (UNLIKELY(!d)) fast_fail("unknown constant");
    return d;
  }
  FORCE_INLINE void tick() {
    if (UNLIKELY(++steps > step_hard)) out_of_steps();
  }
  // The guess in progress has used up its budget: "not equal" means nothing now.
  FORCE_INLINE bool spent() const { return UNLIKELY(steps > step_stop); }
  [[noreturn]] NOINLINE void out_of_steps() noexcept;
  // May whnf_core do anything with it?
  FORCE_INLINE bool may_core(V v) const {
    static_assert(V_APP == 4 && V_PROJ == 5);
    return (at(v).w & 0x1Eu) == (V_APP | VF_CORE);
  }
  FORCE_INLINE V whnf_core(V v, bool cheap_proj = false) {
    if (!may_core(v)) return v;
    const u32 m = cheap_proj ? at(v).corec : at(v).core;
    return m ? m : whnf_core_miss(v, cheap_proj);
  }
  NOINLINE V whnf_core_miss(V v, bool cheap_proj);
  V whnf(V v);
  NOINLINE V whnf_miss(V v);
  FORCE_INLINE bool may_unfold(V v) const { return at(v).w & VF_DELTA; }
  // Its declaration if it unfolds.
  const Decl* is_delta(V v) const { return may_unfold(v) ? decl_of(head(v)) : nullptr; }
  NOINLINE bool unfold(V v, V* out);       // delta, and beta with the arguments at hand
  // A definition that is nothing but a field of its last argument, as Lean makes
  // one for every field of a structure: how many arguments it has, which field
  // it is, and of what. No arguments: the definition is something else.
  struct FieldFn { const Decl* d; u32 arity, sname, idx; };
  FieldFn field_fns[512] = {};
  FORCE_INLINE const FieldFn& field_fn(const Decl* d) {
    FieldFn& f = field_fns[(size_t)(d - G.decls) & 511u];
    if (UNLIKELY(f.d != d)) find_field_fn(f, d);
    return f;
  }
  static void find_field_fn(FieldFn& f, const Decl* d);
  // An instance is a definition that says outright what the fields of its
  // structure are, behind its own arguments and maybe some lets: how many these
  // are, and the row of one of the fields. To find it anew means to walk over
  // all the fields behind it, twenty at times. Row NONE: it does not say so.
  struct FieldRow { const Decl* d; u32 sname, idx, row; u16 arity, lets; };
  static const u32 FIELD_ROWS = 1024;
  FieldRow* field_rows = nullptr;
  bool field_rows_used = false;
  FORCE_INLINE const FieldRow& field_row(const Decl* d, u32 sname, u32 idx) {
    static_assert(FIELD_ROWS == 1u << 10);
    FieldRow& f = field_rows[((u32)(d - G.decls) * 0x9E3779B1u + idx * 0x85EBCA77u) >> 22];
    if (UNLIKELY(f.d != d || f.idx != idx || f.sname != sname)) find_field_row(f, d, sname, idx);
    return f;
  }
  void find_field_row(FieldRow& f, const Decl* d, u32 sname, u32 idx);
  // A call of one, with all its arguments?
  FORCE_INLINE bool is_field_call(V v) {
    if (tag(v) != V_APP || !may_unfold(v)) return false;
    const FieldFn& f = field_fn(decl_of(at(v).a));
    return f.arity && nargs(v) >= f.arity;
  }
  V apply(V f, const V* as, u32 n);        // a function value to arguments, last first
  bool reduce_rec(V v, bool cheap_proj, V* out);
  bool quot_reduce(V v, V* out);
  bool ind_reduce(V v, bool cheap_proj, V* out);
  u32 major_induct(const Decl* rec);
  V to_ctor_when_K(const Decl* induct, u32 nparams, V e);
  V to_ctor_when_structure(const Decl* induct, const Decl* rec, V e);
  NOINLINE bool reduce_proj_core(V c, u32 sname, u32 idx, V* out);
  NOINLINE V read_field(V s, u32 sname, u32 idx);   // a field of what s reduces to, or 0
  // A native function of two numbers with all its arguments?
  bool is_nat_op(V v) const { return (at(v).w & VF_NAT) && nargs(v) == 2; }
  FORCE_INLINE bool reduce_nat(V v, V* out) { return (at(v).w & VF_NAT) && reduce_nat_op(v, out); }
  bool reduce_nat_op(V v, V* out);
  bool is_nat_lit_ext(V v) { return tag(v) == V_NAT || is_const0(v, WK.Nat_zero); }
  V nat_lit_to_ctor(V v);
  V string_lit_to_ctor(V v);
  V byte_array_lit_data(V v);

  // ---- typing (fast_tc.cpp)
  // The type of a value that is known to be well typed.
  FORCE_INLINE V type_of(V v) {
    u32 m = at(v).ty & ID_MASK;
    return LIKELY(m) ? m : type_of_miss(v);
  }
  NOINLINE V type_of_miss(V v);
  NOINLINE V type_of_app(V v);
  NOINLINE V infer_lit(V v);
  NOINLINE V const_type(V c);
  // The type of a row at the values of its variables. CHK: check it as well,
  // and all rows it is made of; else it is known to be well typed.
  template <bool CHK> FORCE_INLINE V type_row(size_t row, const V* top, u64 cx) {
    vec::Kept wait;
    return type_row<CHK>(row, top, cx, wait);
  }
  template <bool CHK> FORCE_INLINE V type_row(size_t row, const V* top, u64 cx, vec::Kept& wait) {
    const Row& n = G.nodes[row];
    if ((n.w & 15u) == T_BVAR) {
      DCHECK(n.a < (cx >> 32) && top[n.a] > PH);
      return type_of(top[n.a]);
    }
    if (n.w < (1u << SUP_SHIFT)) {
      if ((n.w & 15u) == T_CONST) return type_const(row, n, cx);
      return type_closed<CHK>(row, if_flag(n.w, F_LPARAM, (u32)cx));
    }
    return type_open<CHK>(row, top, cx, wait);
  }
  template <bool CHK> NOINLINE V typed(u32 row, const V* top, u64 cx);   // the same by a call, see value()
  template <bool CHK> V type_closed(u32 row, u32 sub);
  template <bool CHK> V type_open(u32 row, const V* top, u64 cx, vec::Kept& wait);
  template <bool CHK> NOINLINE V type_miss(u32 row, const V* top, u64 cx);
  template <bool CHK> V type_app(size_t row, const V* top, u64 cx);
  template <bool CHK> NOINLINE V type_app_call(u32 row, const V* top, u64 cx);
  template <bool CHK> NOINLINE V type_lam(u32 row, const V* top, u64 cx);
  template <bool CHK> NOINLINE V type_pi(u32 row, const V* top, u64 cx);
  template <bool CHK> NOINLINE V type_let(u32 row, const V* top, u64 cx);
  template <class F> V proj_type(V stype, u32 sname, u32 idx, F&& structure);
  NOINLINE V proj_type_slow(V type, u32 sname, u32 idx, V s, bool prop_type);
  // Check a row against the type it is to have; for a function, binder by binder.
  NOINLINE void check_row(u32 row, const V* top, u64 cx, V type);
  NOINLINE void check_fun(u32 row, const V* top, u64 cx, V type);
  V check_arg(size_t row, const V* top, u64 cx, size_t dom_row, const V* dtop, u64 dcx, bool need, V known);
  NOINLINE V check_lam_arg(u32 row, const V* top, u64 cx, u32 dom_row, const V* dtop, u64 dcx, bool need, V known);
  NOINLINE void match_arg(u32 row, V A, V D);
  NOINLINE V type_redex(u32 row, const V* top, u64 cx);
  NOINLINE V type_twice(u32 lam, const V* top, u64 cx, V T);
  // The value of the application that is typed next, if it is known and shows
  // all of the row; for type_app alone, which takes it at once.
  V shown = 0;
  // Check a row whose value x is known: the type. all: x shows all of the row.
  V type_valued(u32 row, const V* top, u64 cx, V x, bool all);
  // Check that a row is a type, and give its value and its sort.
  V check_type(u32 row, const V* top, u64 cx, V* sort = nullptr);
  NOINLINE V check_dom(u32 row, const V* top, u64 cx, V D);
  NOINLINE void check_let(u32 row, const V* top, u64 cx);
  bool simple_step(u32 row);
  template <bool CHK> V* enter_lets(u32& row, const V* top, u64& cx);
  V ensure_sort(V t);
  V ensure_pi(V t);
  bool is_prop(V type);                    // the type is a proposition
  int known_proof(V v) const;              // is it a proof, as far as that shows
  bool is_proof(V v);
  // The arguments that two applications need not have in common to be equal.
  FORCE_INLINE u64 skip_args(V v) const {
    const V h = at(v).a;
    if (tag(h) != V_CONST) return 0;
    const u64 ci = info(h);
    return nargs(v) >= ((ci >> CI_ARITY_SHIFT) & 127u) ? ci & CI_SKIP : 0;
  }
  // The i-th from the end of n arguments is among them.
  FORCE_INLINE static bool skipped(u64 skip, u32 n, u32 i) {
    const u32 k = n - 1 - i;
    return k < CI_ARGS && ((skip >> k) & 1u);
  }
  V open_local(V dom);
  void close_locals(u32 left);

  // ---- conversion (fast_tc.cpp)
  bool def_eq(V a, V b);
  int closed_bool(V v, u32 expected, u64 budget) noexcept;   // it catches what it throws, and FTLC wants to be told
  bool decide(V v, u32 expected);
  bool nat_translation(V fn, V a, V* out);
  bool reduce_list(V v, V* out);
  bool reduce_length(V v, V* out);
  NOINLINE bool def_eq_core(V a, V b);
  int quick(V a, V b);
  bool known_eq(V a, V b);
  void put_eq(V a, V b);
  NOINLINE bool def_eq_binding(V a, V b);
  bool same_reads(u32 ra, const V* ta, u64 ca, u32 rb, const V* tb, u64 cb);
  bool def_eq_levels(u32 list1, u32 list2);
  bool def_eq_args(V a, V b);
  // The same function with as many arguments on both sides (its universe
  // levels, or the structure it is projected from, may still differ).
  bool same_call(V a, V b) const;
  bool same_result(V t, V s) const;
  bool may_reduce(V head) const;           // a call of it may be more than its head and arguments
  bool def_eq_heads(V f, V g);             // of a same_call
  bool def_eq_call(V a, V b);              // equal heads and arguments, for a same_call
  bool guess_args(V a, V b);               // the arguments, in a guess that remembers which were too much
  int probe_call(V a, V b, u64 budget = 0);   // ... on a budget: 1, 0, or -1 for "cannot say"
  template <class F> int guess(u64 key, u64 budget, F&& f);
  bool def_eq_app(V a, V b);
  int proof_irrel(V a, V b);
  bool same_sum(V nested, V flat);
  int def_eq_offset(V a, V b);
  // Two calls whose arguments may be equal, as far as a guess has shown; or
  // none, which is 0.
  struct Unsettled { V t = 0, s = 0; };
  NOINLINE int lazy_delta(V& a, V& b, Unsettled pair);
  enum Status { ST_CONTINUE, ST_UNKNOWN, ST_EQUAL, ST_DIFF };
  bool can_step(V v);                      // unfolds, or is a projection that may reduce
  V step(V v);                             // one unfolding, and what follows from it
  int step_on_budget(V v, V* out, u64 budget, bool far);
  bool step_or_settle(V v, V* out, bool far, Unsettled& pair);
  Status lazy_delta_step(V& a, V& b, Unsettled& pair);
  bool lazy_delta_proj(V a, V b, u32 sname, u32 idx);
  bool try_unfold_proj_app(V e, V* out);
  bool try_eta(V a, V b);
  bool try_eta_rec(V t, V s, int* res);
  bool try_eta_struct(V a, V b);
  int try_string_lit(V t, V s);
  bool is_unit_like(V t);
  bool is_unit_like_core(V t);
  bool def_eq_unit_like(V a, V b);
  bool is_nat_zero(V v) {
    return is_const0(v, WK.Nat_zero) || (tag(v) == V_NAT && nat_small(v) && nat_u64(v) == 0);
  }
  bool is_nat_succ(V v, V* pred);
};

// A constant without levels that the kernel knows by name.
#define WKV(id) wk(WKI_##id, WK.id)
#define FK_CHECK_STACK() \
  do { if (UNLIKELY(stack_below(stack_limit))) stack_exhausted(); } while (0)

template <> V FK::miss<FK::VALUE>(u32 row, const V* top, u64 cx);
template <> V FK::miss<FK::TYPE>(u32 row, const V* top, u64 cx);
template <> V FK::miss<FK::TYPE_CHECKED>(u32 row, const V* top, u64 cx);
template <> NOINLINE V FK::cached_miss<FK::TYPE_CHECKED>(u32 row, const V* top, u64 cx, Loose* e, const vec::Kept& wait);
extern template V FK::type_closed<false>(u32 row, u32 sub);
extern template V FK::type_open<false>(u32 row, const V* top, u64 cx, vec::Kept& wait);

// What a row that is no function and reads variables is worth in this frame.
// Most often the cache knows, and that way needs no stack. If it does not know,
// the entry gets its key at once, and nothing has to be kept.
template <bool GUESS> FORCE_INLINE V FK::cached_value(size_t row, const V* top, u64 cx, V guess) {
  const Row& n = G.nodes[row];
  // At least one bit is set, unless the row reads further than its word shows.
  // Then the last one is, SUP_OVF, and so all above it are, which is not near.
  const u64 m = (u64)((i64)(i32)n.w >> SUP_SHIFT);
  if (UNLIKELY(!vec::near(m))) return cached_far<VALUE>(row, top, cx);
  const vec::Key key = vec::near_key(m, top, first_copy(row, n), (u32)cx);
  Loose* const e = &loose_place(key);
  if (LIKELY(vec::is_key(e->key, key))) {
    if (LIKELY(e->val != 0)) {
      count_hit();
      return known(e->val);
    }
  } else {
    vec::put_key(e->key, key);
  }
  return GUESS ? value_miss_as(row, top, cx, e, guess) : value_miss(row, top, cx, e);
}

// The same for its type. Much else goes on while a type is worked out, so the
// key waits.
template <FK::Kind K> V FK::cached(size_t row, const V* top, u64 cx, vec::Kept& wait) {
  static_assert(K != VALUE);
  const Row& n = G.nodes[row];
  const u64 m = (u64)((i64)(i32)n.w >> SUP_SHIFT);
  if (UNLIKELY(!vec::near(m))) return cached_far<K>(row, top, cx);
  const vec::Key key = vec::near_key(m, top, first_copy(row, n), (u32)cx);
  Loose* const e = &loose_place(key);
  if (LIKELY(vec::is_key(e->key, key))) {
    const u32 had = e->typ;
    if (LIKELY(had != 0) && (K != TYPE_CHECKED || !(had & UNCHECKED))) {
      count_hit();
      return had & ID_MASK;
    }
  }
  vec::keep(key, wait);
  return cached_miss<K>(row, top, cx, e, wait);
}

template <FK::Kind K> NOINLINE V FK::cached_miss(u32 row, const V* top, u64 cx, Loose* e, const vec::Kept& wait) {
  const V v = miss<K>(row, top, cx);
  const vec::Key key = vec::kept(wait);
  if (!vec::is_key(e->key, key)) vec::put_key(e->key, key);   // both not known
  put_typ(e, v | mark<K>(0));
  return v;
}

// The same for rows whose variables lie far apart, or are many, or are none: a
// row with very many binders may not show that it is closed.
template <FK::Kind K> NOINLINE V FK::cached_far(u32 row, const V* top, u64 cx) {
  const Row& n = G.nodes[row];
  // A chain of applications can read successively longer prefixes of
  // the frame. Copying every prefix into V_RUN costs quadratic space.
  if ((n.hi & HI_MORE) && !seen_wide(row, K == VALUE)) return miss<K>(row, top, cx);
  const u64 m = reads(row);
  if (UNLIKELY(vec::count(m) - 1 >= KEY_VALUES || m >> 63)) return cached_run<K>(row, top, cx);
  const u32 r = first_copy(row, n), sub = (u32)cx;
  const vec::Key key = vec::near(m) ? vec::near_key(m, top, r, sub) : vec::far_key(m, top, r, sub);
  Loose* const e = &loose_place(key);
  if (vec::is_key(e->key, key)) {
    const u32 had = K == VALUE ? e->val : e->typ;
    if (LIKELY(had != 0) && (K != TYPE_CHECKED || !(had & UNCHECKED))) {
      count_hit();
      if (K == VALUE) left_out += had >> 31;
      return had & ID_MASK;
    }
  }
  if constexpr (K == VALUE) {
    if (!vec::is_key(e->key, key)) vec::put_key(e->key, key);
    return value_miss(row, top, cx, e);
  } else {
    vec::Kept wait;
    vec::keep(key, wait);
    return cached_miss<K>(row, top, cx, e, wait);
  }
}

// The same for rows that read more: a record in the store holds what is known.
template <FK::Kind K> NOINLINE V FK::cached_run(u32 row, const V* top, u64 cx) {
  const V r = mk_closure(V_RUN, row, top, cx);
  // The marks are the same as in these caches.
  const u32 had = K == VALUE ? at(r).core : at(r).ty;
  if (had && (K != TYPE_CHECKED || !(had & UNCHECKED))) {
    count_hit();
    if (K == VALUE) left_out += had >> 31;
    return had & ID_MASK;
  }
  const u64 before = left_out;
  V v = keep(r, miss<K>(row, top, cx));
  (K == VALUE ? at(r).core : at(r).ty) = v | mark<K>(before);
  return v;
}
