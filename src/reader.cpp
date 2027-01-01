// Reads a lean4export NDJSON file (format 3.1 or 3.2) into the store.
//
// The file is cut into chunks at line boundaries and the chunks are parsed by
// several threads at once. Every row carries its own id, and ids are dense and
// increasing, so each thread writes its rows straight to their final places
// and the pieces are checked to fit together afterwards. In a malformed file
// two chunks may claim one id: rows are therefore written with atomic stores,
// and nothing reads them for what they mean before the pieces have been seen
// to fit.
//
// What is accepted is what Lean's own reader (LeanExport.Scan) accepts: each
// line is a JSON object, keys in any order, with the JSON whitespace Lean
// allows, strict UTF-8 and escapes; duplicate, unknown and missing keys are
// errors, and a row may only refer to rows before it. Rows written the way
// lean4export writes them take a fast path; any other shape takes the general
// parser below, which decides the same way. (Lean 4.37 read format 3.1 with a
// general JSON reader, which lets more pass: see odd().)
#include "meter.h"
#include "store.h"
#include "vec.h"
#include "wk.h"
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>
#include <thread>
#include <vector>

Store G;
WellKnown WK;
Times g_times;

namespace {

struct ParseError {};
[[noreturn]] NOINLINE void bad() { throw ParseError(); }
// Wrong in format 3.2. In format 3.1 it may be fine: Lean 4.37 passes over
// keys that it does not know, and takes numbers with an exponent and strings with
// half a surrogate pair. No exporter writes any of that. (It takes rows
// whose numbers have gaps as well, but the format does not allow them.)
[[noreturn]] NOINLINE void odd() {
  if (G.format < 32) decline("written as only the reader of Lean 4.37 would take it");
  bad();
}

// ---------------------------------------------------------------------------
// UTF-8, as Lean validates it.

}  // namespace

bool valid_utf8(const u8* s, size_t n) {
  size_t i = 0;
  while (i < n) {
    // skip ASCII eight bytes at a time
    while (i + 8 <= n && (load64(s + i) & 0x8080808080808080ull) == 0) i += 8;
    if (i >= n) break;
    u8 c = s[i];
    if (c < 0x80) { i++; continue; }
    if ((c & 0xE0) == 0xC0) {
      if (i + 1 >= n || (s[i + 1] & 0xC0) != 0x80) return false;
      u32 r = ((u32)(c & 0x1F) << 6) | (s[i + 1] & 0x3F);
      if (r < 0x80) return false;
      i += 2;
    } else if ((c & 0xF0) == 0xE0) {
      if (i + 2 >= n || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80) return false;
      u32 r = ((u32)(c & 0x0F) << 12) | ((u32)(s[i + 1] & 0x3F) << 6) | (s[i + 2] & 0x3F);
      if (r < 0x800 || (r >= 0xD800 && r <= 0xDFFF)) return false;
      i += 3;
    } else if ((c & 0xF8) == 0xF0) {
      if (i + 3 >= n || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80 ||
          (s[i + 3] & 0xC0) != 0x80)
        return false;
      u32 r = ((u32)(c & 0x07) << 18) | ((u32)(s[i + 1] & 0x3F) << 12) |
              ((u32)(s[i + 2] & 0x3F) << 6) | (s[i + 3] & 0x3F);
      if (r < 0x10000 || r > 0x10FFFF) return false;
      i += 4;
    } else {
      return false;
    }
  }
  return true;
}

namespace {

// ---------------------------------------------------------------------------
// Keys of the format.

enum Key : u8 {
  kUnknown, kAll, kApp, kArg, kAxiom, kBinderInfo, kBody, kBvar, kByteArrayVal, kCidx, kConst,
  kCtor, kCtors, kData, kDef, kExpr, kFn, kForallE, kHasEta, kHasLargeElim, kHasProjections,
  kHints, kI, kIdx, kIe, kIl, kImax, kIn, kInduct, kInductive, kIsImpredicative, kIsK, kIsRec,
  kIsReflexive, kIsUnsafe, kK, kKind, kLam, kLetE, kLevelParams, kMax, kMdata, kMeta, kName,
  kNatVal, kNfields, kNondep, kNum, kNumFields, kNumIndices, kNumMinors, kNumMotives,
  kNumNested, kNumParams, kOpaque, kParam, kPre, kProj, kQuot, kRecs, kRegular, kRhs, kRules,
  kSafety, kSort, kStr, kStrVal, kStruct, kSucc, kThm, kType, kTypeName, kTypes, kUs, kValue
};

struct KeyName {
  const char* s;
  Key k;
};
const KeyName KEYS[] = {
    {"all", kAll}, {"app", kApp}, {"arg", kArg}, {"axiom", kAxiom}, {"binderInfo", kBinderInfo},
    {"body", kBody}, {"bvar", kBvar}, {"byteArrayVal", kByteArrayVal}, {"cidx", kCidx},
    {"const", kConst}, {"ctor", kCtor}, {"ctors", kCtors}, {"data", kData}, {"def", kDef},
    {"expr", kExpr}, {"fn", kFn}, {"forallE", kForallE}, {"hasEta", kHasEta},
    {"hasLargeElim", kHasLargeElim}, {"hasProjections", kHasProjections}, {"hints", kHints},
    {"i", kI}, {"idx", kIdx}, {"ie", kIe}, {"il", kIl}, {"imax", kImax}, {"in", kIn},
    {"induct", kInduct}, {"inductive", kInductive}, {"isImpredicative", kIsImpredicative},
    {"isK", kIsK}, {"isRec", kIsRec}, {"isReflexive", kIsReflexive}, {"isUnsafe", kIsUnsafe},
    {"k", kK}, {"kind", kKind}, {"lam", kLam}, {"letE", kLetE}, {"levelParams", kLevelParams},
    {"max", kMax}, {"mdata", kMdata}, {"meta", kMeta}, {"name", kName}, {"natVal", kNatVal},
    {"nfields", kNfields}, {"nondep", kNondep}, {"num", kNum}, {"numFields", kNumFields},
    {"numIndices", kNumIndices}, {"numMinors", kNumMinors}, {"numMotives", kNumMotives},
    {"numNested", kNumNested}, {"numParams", kNumParams}, {"opaque", kOpaque}, {"param", kParam},
    {"pre", kPre}, {"proj", kProj}, {"quot", kQuot}, {"recs", kRecs}, {"regular", kRegular},
    {"rhs", kRhs}, {"rules", kRules}, {"safety", kSafety}, {"sort", kSort}, {"str", kStr},
    {"strVal", kStrVal}, {"struct", kStruct}, {"succ", kSucc}, {"thm", kThm}, {"type", kType},
    {"typeName", kTypeName}, {"types", kTypes}, {"us", kUs}, {"value", kValue}};
const size_t NKEYS = sizeof(KEYS) / sizeof(KEYS[0]);

// Keys bucketed by length and first byte for a quick lookup.
struct KeyTable {
  u8 start[18][26];   // index + 1 of the first key with this length and letter
  u8 next[NKEYS];     // index + 1 of the next key in the same bucket
  u8 len[NKEYS];
  KeyTable() {
    memset(start, 0, sizeof start);
    memset(next, 0, sizeof next);
    for (size_t i = NKEYS; i-- > 0;) {
      size_t n = strlen(KEYS[i].s);
      len[i] = (u8)n;
      u8& head = start[n][KEYS[i].s[0] - 'a'];
      next[i] = head;
      head = (u8)(i + 1);
    }
  }
};
const KeyTable KT;

FORCE_INLINE Key key_of(const u8* s, size_t n) {
  if (n == 0 || n > 15) return kUnknown;
  u32 c = (u32)s[0] - 'a';
  if (c >= 26) return kUnknown;
  for (u8 i = KT.start[n][c]; i; i = KT.next[i - 1]) {
    if (memcmp(KEYS[i - 1].s, s, n) == 0) return KEYS[i - 1].k;
  }
  return kUnknown;
}

// ---------------------------------------------------------------------------
// One chunk of the file and the worker that parses it.

const size_t PAD = 64;   // zero bytes after the data, so short look-ahead is safe

bool g_general_only = false;   // testing: every line takes the general parser

// Writes to the store while several threads parse.
template <class T, class U> FORCE_INLINE void put_field(T& dst, U v) {
  __atomic_store_n(&dst, (T)v, __ATOMIC_RELAXED);
}
template <class T> FORCE_INLINE T get_field(const T& src) { return __atomic_load_n(&src, __ATOMIC_RELAXED); }

// ---------------------------------------------------------------------------
// What a row's parts tell about it: its attributes, the variables that it
// reads, and which row it is a copy of (store.h). All of it is worked out while
// the row is written, or later if a part is in a chunk that another thread is
// still at. One thread does it, whoever comes first.

// The first row of each class of copies is found through the newest class
// among those of its parts, whose own first row links to the first class made
// so, and an application to the second as well. That settles nearly all: a term
// is mostly the only one to be made of its newest part, and the links of a
// copied term lie together as its rows do. The others are in a table.
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define PLU_TSAN 1
#endif
#endif
#ifdef PLU_DEBUG
// For tests: with PLU_HASH=N only the N lowest bits of a hash's upper half count
// in the table of copies. So nearly all that is there looks the same, or like nothing.
const u64 g_hash_bits = getenv("PLU_HASH") ? ((u64)1 << (32 + atoi(getenv("PLU_HASH")) % 32)) - 1 : ~(u64)0;
#endif
struct CopyTable {
  // Lines of eight places. Each place holds hash << 32 | row + 1. Those of a
  // line are filled one after the other, in an order that is the same for all.
  std::atomic<u64>* slot = nullptr;
  u64 mask = 0;                       // of lines
  size_t bytes = 0;
  static const u32 LINE = 8, FAR = 4;   // how many lines are tried far away

  void open(u64 file_size) {
    u64 n = 1024;
    while (n < file_size / 480) n <<= 1;   // in Mathlib a third of them is used in the end
    mask = n / LINE - 1;
    bytes = (size_t)n * 8;
    slot = (std::atomic<u64>*)reserve_pages(bytes);
  }
  void close() {
    release_pages((void*)slot, bytes);
    slot = nullptr;
  }
  // Which places of a line have this hash, and which are free.
  struct Look {
    u32 same, none;
  };
#if defined(__AVX2__) && !defined(PLU_TSAN)
  // The processor compares all at once, and has them in this order then. What
  // it finds is looked at once more: this is only where to look.
  static FORCE_INLINE u32 place(u32 k) {
    static const u8 AT[LINE] = {0, 1, 4, 5, 2, 3, 6, 7};
    return AT[k];
  }
  static FORCE_INLINE Look look(const std::atomic<u64>* line, u32 h) {
    const __m256 p = _mm256_load_ps((const float*)line), q = _mm256_load_ps((const float*)(line + 4));
    const __m256i hashes = _mm256_castps_si256(_mm256_shuffle_ps(p, q, 0xdd)), rows = _mm256_castps_si256(_mm256_shuffle_ps(p, q, 0x88));
    const u32 same = (u32)_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(hashes, _mm256_set1_epi32((int)h))));
    const u32 none = (u32)_mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(rows, _mm256_setzero_si256())));
    return {same & ~none, none};   // a hash may be 0
  }
#else
  static FORCE_INLINE u32 place(u32 k) { return k; }
  static FORCE_INLINE Look look(const std::atomic<u64>* line, u32 h) {
    Look l{0, 0};
    for (u32 k = 0; k < LINE; k++) {
      const u64 x = line[k].load(std::memory_order_acquire);
      if (!x) {
        l.none = ((1u << LINE) - 1) >> k << k;
        break;
      }
      l.same |= (u32)((u32)(x >> 32) == h) << k;
    }
    return l;
  }
#endif
  // The row among those with this hash for which is(row) holds; if there is
  // none, `id`, which is put in if there is room. The first line that is tried
  // is `near`.
  template <class F> FORCE_INLINE u32 find_or_put(u64 h, u64 near, u32 id, F&& is) {
#ifdef PLU_DEBUG
    h &= g_hash_bits;
#endif
    for (u32 t = 0; t <= FAR; t++) {
      std::atomic<u64>* const line = slot + ((t ? (h >> 20) + t : near) & mask) * LINE;
      Look l = look(line, (u32)(h >> 32));
      for (; l.same; l.same &= l.same - 1) {
        const u32 r = (u32)line[place((u32)__builtin_ctz(l.same))].load(std::memory_order_acquire) - 1;
        if (LIKELY(is(r))) return r;
      }
      for (; l.none; l.none &= l.none - 1) {
        u64 x = 0;
        if (LIKELY(line[place((u32)__builtin_ctz(l.none))].compare_exchange_strong(x, (h >> 32 << 32) | (id + 1), std::memory_order_acq_rel))) return id;
        // Another thread has just taken the place, maybe for the same.
        const u32 r = (u32)x - 1;
        if (x >> 32 == h >> 32 && is(r)) return r;
      }
    }
    return id;
  }
};
CopyTable g_copies;

// The lists of universe levels that constants have, each kept once where there
// is room: then its address tells it from others, and the fast kernel need not
// look at it. Nothing else depends on it.
struct ListTable {
  std::atomic<const u32*>* slot = nullptr;
  u64 mask = 0;
  static const u32 TRIES = 16;
  void open(u64 file_size) {
    u64 n = 256;
    while (n < file_size / 8192 && n < (1u << 20)) n <<= 1;
    mask = n - 1;
    slot = (std::atomic<const u32*>*)reserve_pages((size_t)n * 8);
  }
  void close() {
    release_pages((void*)slot, (size_t)(mask + 1) * 8);
    slot = nullptr;
  }
};
ListTable g_lists;    // the levels of constants
ListTable g_params;   // the parameters of declarations: names, which may get other ids in the end

#ifdef PLU_DEBUG
// For tests: PLU_STALL=N,US,LATE[,1]. When a thread has entered N more rows as
// first copies, it sleeps for US microseconds before the last one's word is
// complete. One at a time does, so that the others go on. And who reads a chunk
// with an even number begins LATE microseconds later, so that others are often
// ahead. With 1 at the end threads sleep while they claim rows instead.
std::atomic<u32> g_stalls{0};
struct Stalls {
  u32 every = 0, us = 0, late = 0, claims = 0;
  Stalls() {
    const char* const how = getenv("PLU_STALL");
    if (how) sscanf(how, "%u,%u,%u,%u", &every, &us, &late, &claims);
  }
};
const Stalls g_stall;
void stall(bool claim = false) {
  static std::atomic_flag asleep = ATOMIC_FLAG_INIT;
  static thread_local u32 n = 0;
  if (!g_stall.every || claim != (g_stall.claims != 0)) return;
  if (++n < g_stall.every || asleep.test_and_set()) return;
  n = 0;
  g_stalls.fetch_add(1);
  usleep(g_stall.us);
  asleep.clear();
}
void stall_chunk(u64 ci) {
  if (g_stall.late && ci % 2 == 0) usleep(g_stall.late);
}
#else
FORCE_INLINE void stall(bool = false) {}
FORCE_INLINE void stall_chunk(u64) {}
#endif

FORCE_INLINE u32 row_word(u32 id) { return __atomic_load_n(&G.nodes[id].w, __ATOMIC_ACQUIRE); }

// Row q, which another row is to be a copy of. It can be found from the moment
// when it is in a link or in the table, and that is a few instructions before
// its word is complete. So who takes it waits for that. Then all that a finished
// row is made of is finished too, first copies included and in whatever chunk
// they are, and a record can be checked while the rest of the file is read. The
// wait ends: each row is written once, and nobody waits between these two.
NOINLINE void wait_for_word(u32 q) {
  while (!(row_word(q) & F_READY)) sched_yield();
}
FORCE_INLINE u32 complete(u32 q) {
  if (UNLIKELY(!(row_word(q) & F_READY))) wait_for_word(q);
  return q;
}
bool g_meanwhile = false;   // are records checked while the file is read?

// The class of a part whose word is w. All variables are one class. There are
// no branches: which it is cannot be foretold.
const u32 VARIABLE = NONE;
FORCE_INLINE u32 class_of(u32 id, u32 w) {
  static_assert(T_BVAR == 0 && VARIABLE == ~0u);
  const u32 variable = (u32)((i32)((w & 15u) - 1) >> 31);
  return (id ^ if_flag(w, F_COPY, id ^ get_field(G.nodes[id].rep))) | variable;
}
FORCE_INLINE bool is_class(u32 id, u32 cls) { return class_of(id, row_word(id)) == cls; }
FORCE_INLINE u64 mask_of(u32 id, u32 w) {
  return (node_sup(w) & (SUP_OVF - 1)) | (u64)get_field(G.nodes[id].hi) << SUP_BITS;
}
FORCE_INLINE u64 mask_of(u32 id) { return mask_of(id, get_field(G.nodes[id].w)); }

// What a row is made of: the classes of its parts (for a projection the name
// and the field in place of the first two), the variables that they read as
// seen from the row, and whether the body of a `let` reads what it binds.
struct Parts {
  u32 ca, cb, cc;
  u32 inner;
  u64 x, y, z;
};

// Do the variables of p.x, p.y and p.z lie among each other as those of q's?
FORCE_INLINE bool same_order(Parts p, Parts q) {
  u64 u = p.x | p.y | p.z, v = q.x | q.y | q.z;
  for (;;) {
    // A run of variables with no gap in either.
    if (!u || !v) return u == v;
    const int s = __builtin_ctzll(u), t = __builtin_ctzll(v);
    u >>= s; p.x >>= s; p.y >>= s; p.z >>= s;
    v >>= t; q.x >>= t; q.y >>= t; q.z >>= t;
    const u64 differ = (p.x ^ q.x) | (p.y ^ q.y) | (p.z ^ q.z);
    if (!differ) return true;
    const int run = __builtin_ctzll(~(u & v));   // there are at most 53 variables
    if (differ & (((u64)1 << run) - 1)) return false;
    u >>= run; p.x >>= run; p.y >>= run; p.z >>= run;
    v >>= run; q.x >>= run; q.y >>= run; q.z >>= run;
  }
}

// Is row q a `let`, a projection or a mark (TAG), and made of these parts?
template <u32 TAG> FORCE_INLINE bool same_row(u32 q, const Parts& p) {
  const Row& r = G.nodes[q];
  if (node_tag(get_field(r.w)) != TAG) return false;
  if (TAG == T_PROJ) return r.a == p.ca && r.b == p.cb && is_class(r.c, p.cc);
  if (!is_class(r.a, p.ca)) return false;
  if (TAG == T_MDATA) return true;
  if (!is_class(r.b, p.cb) || !is_class(r.c, p.cc)) return false;
  const u64 z = mask_of(r.c);
  return (z & 1) == p.inner && same_order(p, Parts{0, 0, 0, 0, mask_of(r.a), mask_of(r.b), z >> 1});
}

// A row has room for a link to one that is made of it, in `rep`, if it is no copy
// itself; and an application for a second one, in `c`. A link says how far away
// the other row is, and in its lowest bits something about what that is made of.
// It is the same for a row and its copies. So nearly all rows that are not what
// is looked for need not be looked at; and they may be anywhere, in no cache.
const u32 MARK_BITS = 6;
const u32 MIDDLE = 1u << (31 - MARK_BITS);   // the other row may be before this one, if a copy was made of a later row
FORCE_INLINE u32 parts_mark(u32 tag, const Parts& p) {
  // Of the variables only what is the same for every copy, and cheap.
  return ((p.ca + ((p.x & p.y) != 0)) * 0x9E3779B1u + (p.cb + (p.x > p.y)) * 0x85EBCA77u + p.cc * 0xC2B2AE3Du +
          tag * 0x27D4EB2Fu + (p.inner << 31)) >> (32 - MARK_BITS);
}
FORCE_INLINE u32 make_link(u32 hang, u32 id, u32 mark) { return (id - hang + MIDDLE) << MARK_BITS | mark; }
// Can there be a link from hang to id? They may be too far from each other.
FORCE_INLINE bool in_reach(u32 hang, u32 id) { return id - hang + MIDDLE - 1 < 2 * MIDDLE - 1; }
FORCE_INLINE u32 linked_row(u32 hang, u32 link) { return hang - MIDDLE + (link >> MARK_BITS); }
FORCE_INLINE bool same_mark(u32 x, u32 y) { return !((x ^ y) & ((1u << MARK_BITS) - 1)); }

// Where to look in the table first: near what is made of the same row.
FORCE_INLINE u64 near_place(u32 hang, u64 h) { return (hang == VARIABLE ? h >> 24 : (u64)hang >> 5) + (h & 1); }
template <u32 TAG> NOINLINE u32 copy_in_table(u32 id, u32 hang, const Parts& p) {
  u64 h = ((u64)p.ca << 32 | p.cb) * 0x9E3779B97F4A7C15ull;
  const u64 u = p.x | p.y | p.z, both = p.x & (p.y | p.z);
  const u64 low = u & (0 - u);
  h = (h ^ (h >> 29) ^ ((u64)p.cc << 8 | TAG << 1 | p.inner)) * 0xD6E8FEB86659FD93ull;
  h = (h ^ (h >> 31) ^ ((both != 0) | (u64)((p.x & low) != 0) << 1 | (u64)((p.y & low) != 0) << 2 |
                        (u64)(p.x > p.y) << 3 | (u64)((both & (both - 1)) != 0) << 4)) *
      0xC2B2AE3D27D4EB4Full;
  h ^= h >> 32;
  const u32 r = g_copies.find_or_put(h, near_place(hang, h), id, [&](u32 q) { return same_row<TAG>(q, p); });
  return r == id ? id : complete(r);
}

// The first copy of row `id`, or `id` itself if this is the first; `hang` is
// the newest class among those of its parts, which are ready.
template <u32 TAG> FORCE_INLINE u32 copy_of(u32 id, u32 hang, const Parts& p) {
  if (LIKELY(hang != VARIABLE)) {
    const u32 mine = make_link(hang, id, parts_mark(TAG, p));
    for (u32* link = &G.nodes[hang].rep;; link = &G.nodes[hang].c) {
      u32 q = __atomic_load_n(link, __ATOMIC_ACQUIRE);
      if (!q && in_reach(hang, id) && __atomic_compare_exchange_n(link, &q, mine, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return id;
      if (q && same_mark(q, mine)) {
        const u32 r = linked_row(hang, q);
        if (same_row<TAG>(r, p)) return complete(r);
      }
      if (link == &G.nodes[hang].c || node_tag(get_field(G.nodes[hang].w)) != T_APP) break;
    }
  }
  return copy_in_table<TAG>(id, hang, p);
}
FORCE_INLINE u32 newest(u32 a, u32 b) { return (i32)a > (i32)b ? a : b; }   // VARIABLE is older than all

// Write a row's word when all else is there: from now on others may use the row.
FORCE_INLINE void put_word(u32& dst, u32 v) { __atomic_store_n(&dst, v, __ATOMIC_RELEASE); }

bool finish_pair(const Rows nodes, u32 id, u32 kind, u32 a, u32 b);
// Finish the row, whose own fields are written: w is the word without its
// attributes. False if a part is not ready.
NOINLINE bool finish_row(u32 id, u32 w, u32 a, u32 b, u32 c) {
  const Rows nodes = G.nodes;
  Row& n = nodes[id];
  const u32 tag = w & 15u;
  const u32 MASK = ~0u << SUP_SHIFT;
  u32 hi = 0;
  auto done = [&](u32 word) {
    if (UNLIKELY(hi != 0)) put_field(n.hi, hi);
    put_word(n.w, w | word | F_READY);
    return true;
  };
  // r: the first copy.
  auto done_as = [&](u32 word, u32 r) {
    if (r != id) {
      put_field(n.rep, r);
      word |= F_COPY;
    } else {
      stall();
    }
    return done(word);
  };
  switch (tag) {
    case T_BVAR:
      if (LIKELY(a < SUP_BITS)) return done(1u << (SUP_SHIFT + a));
      hi = a < SUP_KNOWN ? 1u << (a - SUP_BITS) : HI_MORE;
      return done(SUP_OVF << SUP_SHIFT);
    case T_SORT: {
      const u8 f = get_field(G.level_flags[a]);
      if (!(f & LV_READY)) return false;
      return done(f & LV_PARAM ? F_LPARAM : 0);
    }
    case T_CONST: {
      const u32* us = (const u32*)(uintptr_t)((u64)b | ((u64)c << 32));
      u8 all = LV_READY, any = 0;
      for (u32 i = 1; i <= us[0]; i++) {
        const u8 f = get_field(G.level_flags[us[i]]);
        all &= f;
        any |= f;
      }
      if (!all) return false;
      return done(any & LV_PARAM ? F_LPARAM : 0);
    }
    case T_APP: case T_LAM: case T_PI: return finish_pair(nodes, id, w, a, b);
    case T_LET: {
      const u32 x = row_word(a), y = row_word(b), z = row_word(c);
      if (UNLIKELY(!(x & y & z & F_READY))) return false;
      const u64 mx = mask_of(a, x), my = mask_of(b, y), mz = mask_of(c, z);
      const u32 flags = (x | y | z) & F_LPARAM;
      const u64 more = (u64)HI_MORE << SUP_BITS;
      if (UNLIKELY((mx | my | mz) & more)) {
        const u64 m = mx | my | ((mz & ~more) >> 1) | more | ((mz & more) >> 1);
        hi = (u32)(m >> SUP_BITS);
        return done(flags | ((u32)(m & (SUP_OVF - 1)) | SUP_OVF) << SUP_SHIFT);
      }
      const u64 m = mx | my | mz >> 1;
      if (!m) return done(flags);
      hi = (u32)(m >> SUP_BITS);
      const u32 at = flags | ((u32)(m & (SUP_OVF - 1)) | (hi ? SUP_OVF : 0)) << SUP_SHIFT;
      const u32 ca = class_of(a, x), cb = class_of(b, y), cc = class_of(c, z);
      return done_as(at, copy_of<T_LET>(id, newest(newest(ca, cb), cc),
                                        Parts{ca, cb, cc, (u32)(mz & 1), mx, my, mz >> 1}));
    }
    case T_PROJ: {
      const u32 x = row_word(c);
      if (UNLIKELY(!(x & F_READY))) return false;
      const u32 at = x & (F_LPARAM | MASK);
      hi = get_field(nodes[c].hi);
      if (at < (1u << SUP_SHIFT) || (hi & HI_MORE)) return done(at);
      const u32 cc = class_of(c, x);
      return done_as(at, copy_of<T_PROJ>(id, cc, Parts{a, b, cc, 0, 0, 0, 0}));
    }
    case T_MDATA: {
      const u32 x = row_word(a);
      if (UNLIKELY(!(x & F_READY))) return false;
      const u32 at = x & (F_LPARAM | MASK);
      hi = get_field(nodes[a].hi);
      if (at < (1u << SUP_SHIFT) || (hi & HI_MORE)) return done(at);
      const u32 ca = class_of(a, x);
      return done_as(at, copy_of<T_MDATA>(id, ca, Parts{ca, 0, 0, 0, 0, 0, 0}));
    }
    default: return done(0);   // literals
  }
}
// Rows with two parts: applications, four rows of five, and binders, most of
// the others. For new ones nearly everything is written out in one loop, which
// keeps the store's address and all else in registers.

FORCE_INLINE u32 word_in(const Rows nodes, size_t id) { return __atomic_load_n(&nodes[id].w, __ATOMIC_ACQUIRE); }
FORCE_INLINE u32 class_in(const Rows nodes, size_t id, u32 w) {
  const u32 rep = get_field(nodes[id].rep), c = w & F_COPY ? rep : (u32)id;
  return w & 15u ? c : VARIABLE;
}

// The variables of a part are taken from its word as they lie there, from
// SUP_SHIFT on, and those that Row::hi has come behind them. The body of a
// binder has them one place further out, and in the first the binder's own.
const u64 READS = ~(u64)0 << SUP_SHIFT, NOT_KNOWN = (u64)HI_MORE << (SUP_SHIFT + SUP_BITS);
const u32 WIDE_WORD = SUP_OVF << SUP_SHIFT, NEAR_READS = WIDE_WORD - (1u << SUP_SHIFT);
static_assert(WIDE_WORD == 1u << 31 && SUP_SHIFT + SUP_BITS == 31);
FORCE_INLINE u64 with_more(const Rows nodes, size_t id, u32 w) {
  return (w & ~WIDE_WORD) | (u64)get_field(nodes[id].hi) << (SUP_SHIFT + SUP_BITS);
}
FORCE_INLINE u64 seen_from(u32 kind, u64 w) { return kind == T_APP ? w : w >> 1; }
// What counts as a variable. Whether a part of an application names a universe
// parameter may stay among them: that is the same for all parts of a class.
FORCE_INLINE u64 reads_mask(u32 kind) { return kind == T_APP ? READS | F_LPARAM : READS; }

// How the variables of two parts lie among each other: they are numbered
// without gaps. The parts of all copies have the same numbers, and of the rows
// with parts of these classes no others have. (Does a body read its binder's
// own variable? All of a class read equally many, so that shows in the number of
// the others.) Where the processor can't do that, the variables stay where they are.
struct Order {
  u64 x, y;
};
// From the words of both parts, and all the variables that they read.
FORCE_INLINE Order order_by(u32 kind, u64 v, u64 w, u64 reads) {
  const u64 y = seen_from(kind, w);
#if defined(__BMI2__)
  return {_pext_u64(v, reads), _pext_u64(y, reads)};
#else
  return {v & reads, y & reads};
#endif
}
FORCE_INLINE bool same_order(Order s, Order t) {
#if defined(__BMI2__)
  return ((s.x ^ t.x) | (s.y ^ t.y)) == 0;
#else
  return same_order(Parts{0, 0, 0, 0, s.x, s.y, 0}, Parts{0, 0, 0, 0, t.x, t.y, 0});
#endif
}
// Something about it that is the same for all copies.
FORCE_INLINE Order any_order(Order s) {
#if defined(__BMI2__)
  return s;
#else
  return {(u64)((s.x & s.y) != 0), (u64)(s.x > s.y)};
#endif
}
FORCE_INLINE u32 pair_mark(u32 kind, u32 ca, u32 cb, Order s) {
  s = any_order(s);
  return ((ca + (u32)s.x) * 0x9E3779B1u + (cb + (u32)s.y) * 0x85EBCA77u + (kind - T_APP) * 0x27D4EB2Fu) >> (32 - MARK_BITS);
}

// Is this row, of the same kind, made of parts of these classes, whose variables lie like this?
FORCE_INLINE bool same_parts(const Rows nodes, const Row& r, u32 kind, u32 ca, u32 cb, Order s) {
  const size_t a = r.a, b = r.b;
  const u32 v = word_in(nodes, a), w = word_in(nodes, b);
  if ((class_in(nodes, a, v) ^ ca) | (class_in(nodes, b, w) ^ cb)) return false;
  if (LIKELY((i32)(v | w) >= 0)) return same_order(s, order_by(kind, v, w, (v | (u32)seen_from(kind, w)) & (u32)reads_mask(kind)));
  const u64 x = with_more(nodes, a, v), y = with_more(nodes, b, w);
  return same_order(s, order_by(kind, x, y, (x | seen_from(kind, y)) & reads_mask(kind)));
}
FORCE_INLINE bool same_pair(const Rows nodes, size_t q, u32 kind, u32 ca, u32 cb, Order s) {
  const Row& r = nodes[q];
  return node_tag(get_field(r.w)) == kind && same_parts(nodes, r, kind, ca, cb, s);
}
// Look for the first copy of a row that is made of these parts: copy(r) if it is
// r, first() if it is the row itself. With SECOND the first link, which leads
// from a row that is no variable, has been looked at already.
template <bool SECOND, class First, class Copy>
FORCE_INLINE void look_for_copy(const Rows nodes, u32 id, u32 kind, u32 ca, u32 cb, Order s, u32 mark, First&& first, Copy&& copy) {
  const u32 hang = newest(ca, cb);
  const bool no_variable = SECOND || LIKELY(hang != VARIABLE);
  if (no_variable) {
    const u32 mine = make_link(hang, id, mark);
    Row& h = nodes[hang];
    for (bool second = SECOND;; second = true) {
      if (second && node_tag(get_field(h.w)) != T_APP) break;
      u32* const link = second ? &h.c : &h.rep;
      u32 q = __atomic_load_n(link, __ATOMIC_ACQUIRE);
      if (!q && in_reach(hang, id) && __atomic_compare_exchange_n(link, &q, mine, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return first();
      if (same_mark(q, mine) && q) {
        const u32 r = linked_row(hang, q);
        if (LIKELY(same_pair(nodes, r, kind, ca, cb, s))) return copy(r);
      }
      if (second) break;
    }
  }
  const Order o = any_order(s);
  const u64 h = vec::step(vec::step(kind, (u64)cb << 32 | ca), o.x ^ o.y << 32) * 0x9E3779B97F4A7C15ull;
  const u64 near = no_variable ? (hang >> 5) + (h & 1) : h >> 24;
  const u32 r = g_copies.find_or_put(h, near, id, [&](u32 q) { return same_pair(nodes, q, kind, ca, cb, s); });
  if (r == id) first();
  else copy(r);
}
// Finish an application or a binder, whatever it reads.
FORCE_INLINE bool finish_pair(const Rows nodes, u32 id, u32 kind, u32 a, u32 b) {
  Row& n = nodes[id];
  const u32 v = word_in(nodes, a), w = word_in(nodes, b);
  if (UNLIKELY(!(v & w & F_READY))) return false;
  u32 word = ((v | w) & F_LPARAM) | kind | F_READY;
  const u64 x = with_more(nodes, a, v), y = with_more(nodes, b, w), more = (x | y) & NOT_KNOWN;
  // A body may read the first variable beyond the known ones.
  const u64 reads = more ? (x | seen_from(kind, y & ~NOT_KNOWN) | seen_from(kind, y & NOT_KNOWN) | NOT_KNOWN) & READS
                         : (x | seen_from(kind, y)) & READS;
  if (reads) {
    const u32 hi = (u32)(reads >> (SUP_SHIFT + SUP_BITS));
    if (hi) {
      put_field(n.hi, hi);
      word |= WIDE_WORD;
    }
    word |= (u32)reads & NEAR_READS;
    if (!more) {
      const u32 ca = class_in(nodes, a, v), cb = class_in(nodes, b, w);
      const Order s = order_by(kind, x, y, (x | seen_from(kind, y)) & reads_mask(kind));
      look_for_copy<false>(nodes, id, kind, ca, cb, s, pair_mark(kind, ca, cb, s), [] { stall(); }, [&](u32 r) {
        put_field(n.rep, complete(r));
        word |= F_COPY;
      });
    }
  }
  put_word(n.w, word);
  return true;
}

// The same for a new row. Most need nothing but the first link. So that much is
// done here, and everything else by functions that finish the row: then nothing
// but the state of the loop below outlives a call, and the rest can stay in registers.
template <bool APP, bool SECOND> NOINLINE void finish_with(size_t id, u64 word, u32 ca, u32 cb, u64 x, u64 y) {
  const Rows nodes = G.nodes;
  const u32 kind = APP ? T_APP : (u32)word & 15u;
  Row& n = nodes[id];
  look_for_copy<SECOND>(nodes, (u32)id, kind, ca, cb, {x, y}, (u32)(word >> 32), [&] {
    stall();
    put_word(n.w, (u32)word);
  }, [&](u32 r) {
    put_field(n.rep, complete(r));
    put_word(n.w, (u32)word | F_COPY);
  });
}
NOINLINE void finish_new_row(size_t row, u32 kind) { finish_row((u32)row, kind, G.nodes[row].a, G.nodes[row].b, 0); }
template <bool APP, class List> FORCE_INLINE void finish_new_pair(const Rows nodes, size_t row, u32 kind, List& late) {
  Row& n = nodes[row];
  const size_t a = n.a, b = n.b;
  const u32 v = word_in(nodes, a), w = word_in(nodes, b);
  if (UNLIKELY(!(v & w & F_READY))) {
    late.push((u32)row);
    return;
  }
  Order s;
  u32 word;
  if (LIKELY((i32)(v | w) >= 0)) {
    const u32 reads = (v | (u32)seen_from(kind, w)) & (u32)reads_mask(kind);
    word = (APP ? reads : reads | ((v | w) & F_LPARAM)) | kind | F_READY;
    if (UNLIKELY(reads < (1u << SUP_SHIFT))) {
      put_word(n.w, word);
      return;
    }
    s = order_by(kind, v, w, reads);
  } else {
    const u64 x = with_more(nodes, a, v), y = with_more(nodes, b, w);
    if (UNLIKELY((x | y) & NOT_KNOWN)) {
      finish_new_row(row, kind);   // its parts are ready
      return;
    }
    const u64 reads = (x | seen_from(kind, y)) & reads_mask(kind);
    const u32 hi = (u32)(reads >> (SUP_SHIFT + SUP_BITS));
    word = ((v | w) & F_LPARAM) | ((u32)reads & NEAR_READS) | kind | F_READY;
    if (LIKELY(APP || hi)) {
      put_field(n.hi, hi);
      word |= WIDE_WORD;
    }
    s = order_by(kind, x, y, reads);
  }
  const u32 ca = class_in(nodes, a, v), cb = class_in(nodes, b, w), newer = newest(ca, cb), mark = pair_mark(kind, ca, cb, s);
  if (LIKELY(newer != VARIABLE)) {
    const size_t hang = newer;
    u32 q = __atomic_load_n(&nodes[hang].rep, __ATOMIC_ACQUIRE);
    if (!q) {
      const u32 far = (u32)(row - hang) + MIDDLE;
      if (LIKELY(far - 1 < 2 * MIDDLE - 1) &&
          LIKELY(__atomic_compare_exchange_n(&nodes[hang].rep, &q, far << MARK_BITS | mark, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))) {
        stall();
        put_word(n.w, word);
        return;
      }
    } else if (((q ^ mark) & ((1u << MARK_BITS) - 1)) == 0) {
      const size_t r = hang - MIDDLE + (q >> MARK_BITS);
      if (LIKELY((word_in(nodes, r) & (15u | F_READY)) == (kind | F_READY)) && LIKELY(same_parts(nodes, nodes[r], kind, ca, cb, s))) {
        put_field(n.rep, (u32)r);
        put_word(n.w, word | F_COPY);
        return;
      }
    } else {
      finish_with<APP, true>(row, (u64)mark << 32 | word, ca, cb, s.x, s.y);
      return;
    }
  }
  finish_with<APP, false>(row, (u64)mark << 32 | word, ca, cb, s.x, s.y);
}
template <class List> NOINLINE void finish_no_app(size_t row, u32 kind, List& late) {
  static_assert(T_LAM == T_APP + 1 && T_PI == T_APP + 2);
  const Row& n = G.nodes[row];
  if (LIKELY(kind - T_LAM <= T_PI - T_LAM)) finish_new_pair<false>(G.nodes, row, kind, late);
  else if (UNLIKELY(!finish_row((u32)row, kind, n.a, n.b, get_field(n.c)))) late.push((u32)row);
}
// The first link that leads to a row's copies hangs on the first copy of its newer
// part. The parts have been asked for long ago (Worker::put), but half of all rows are
// copies, and then their first copy lies elsewhere, often far away. A few rows ahead
// the parts are there and say where. If a part is one of the rows in between, it isn't
// finished, and has nothing to say yet.
const u32 HANG_AHEAD = 10;
static const bool g_hang_ahead = [] { const char* const s = getenv("PLU_HANG"); return !s || s[0] != '0'; }();
FORCE_INLINE void fetch_hang(const Rows nodes, size_t row) {
  const Row& n = nodes[row];
  if (UNLIKELY(node_tag(get_field(n.w)) - T_APP > T_PI - T_APP)) return;
  const size_t a = get_field(n.a), b = get_field(n.b);
  const u32 hang = newest(class_in(nodes, a, get_field(nodes[a].w)), class_in(nodes, b, get_field(nodes[b].w)));
  if (LIKELY(hang != VARIABLE)) nodes.fetch(hang);
}
// Finish the new rows from `row` to `end`. Those with a part that is not ready go to `late`.
template <class List> NOINLINE void finish_rows_to(const Rows nodes, size_t row, const size_t end, List& late) {
  const size_t ahead = g_hang_ahead ? row_at(HANG_AHEAD) : (size_t)1 << 40;
  for (; row < end; row += row_at(1)) {
    if (LIKELY(row + ahead < end)) fetch_hang(nodes, row + ahead);
    const u32 kind = get_field(nodes[row].w);
    if (LIKELY(kind == T_APP)) finish_new_pair<true>(nodes, row, T_APP, late);
    else finish_no_app(row, kind, late);
  }
}

// ---- rows that had to wait for another chunk
// Is all there that the row needs? Once it is, it stays so.
FORCE_INLINE bool parts_ready(const Row& n, u32 w) {
  auto row = [](u32 id) { return (row_word(id) & F_READY) != 0; };
  auto level = [](u32 l) { return (get_field(G.level_flags[l]) & LV_READY) != 0; };
  switch (node_tag(w)) {
    case T_APP: case T_LAM: case T_PI: return row(n.a) && row(n.b);
    case T_LET: return row(n.a) && row(n.b) && row(n.c);
    case T_PROJ: return row(n.c);
    case T_MDATA: return row(n.a);
    case T_SORT: return level(n.a);
    case T_CONST: {
      const u32* us = const_levels(n);
      for (u32 i = 1; i <= us[0]; i++)
        if (!level(us[i])) return false;
      return true;
    }
    default: return true;
  }
}
// Finish such a row. False if a part is not ready. Several threads may come to it
// at once, each for a row that is made of it. The first takes it, the others wait
// until its word is there: a record with it may be checked from then on, so no
// second thread may write to it. The wait ends, since who has taken a row waits
// at most for a word that is about to be written (see wait_for_word).
const u32 TAKEN = F_FVAR;   // in a word that is not complete; and no row of the export has a free variable
FORCE_INLINE bool finish_late(u32 id) {
  Row& n = G.nodes[id];
  u32 w = row_word(id);
  if (w & F_READY) return true;
  if (!parts_ready(n, w)) return false;
  if ((w & TAKEN) || !__atomic_compare_exchange_n(&n.w, &w, w | TAKEN, false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
    complete(id);
    return true;
  }
  const bool done = finish_row(id, w, n.a, n.b, get_field(n.c));
  DCHECK(done);
  return done;
}
// Finish a list of them, the oldest first. What is not ready even then is left to `rest`.
template <class F> void finish_list(const u32* list, u32 n, F&& rest) {
  const Rows nodes = G.nodes;
  for (u32 i = 0; i < n; i++) {
    if (i + 24 < n) nodes.fetch(list[i + 24]);
    if (i + 12 < n) {
      const Row& r = nodes[list[i + 12]];
      nodes.fetch(r.a);
      nodes.fetch(r.b);
    }
    if (UNLIKELY(!finish_late(list[i]))) rest(list[i]);
  }
}

// ---------------------------------------------------------------------------
// Names and their hashes.

u64 name_key_hash(u32 pre, u32 kind, const u8* s, size_t n, u64 num) {
  if (kind == NK_NUM) return hash3(pre, 0x6e756d, num);
  return hash_bytes(s, n, hash2(pre, kind));
}
u64 name_ent_hash(const NameEnt& en) {
  return name_key_hash(en.pre, name_kind(en), en.str, name_len(en), en.num);
}
FORCE_INLINE u64 name_mark(u64 h, u32 id) { return (h >> 32 << 32) | (id + 1); }
bool name_ent_eq(const NameEnt& x, const NameEnt& y) {
  if (x.pre != y.pre || x.len_kind != y.len_kind) return false;
  if (name_kind(x) == NK_NUM) return x.num == y.num;
  return memcmp(x.str, y.str, name_len(x)) == 0;
}

// How many names there is room for in an index that is made while the file is
// read, and whether a name did not find a place in it after so many tries.
u32 g_name_room = 0;
std::atomic<bool> g_name_index_bad{false};
#ifndef PLU_NAME_TRIES
#define PLU_NAME_TRIES 16384   // no file that Lean writes needs as many
#endif

// How many names, levels and expressions the chunks define that are fitted
// together. Records that are checked while the file is read are made of these,
// and nobody writes to them any more. Only in a broken file does a later chunk
// use such a number again. Its thread first says from which number on it will
// write, and then looks here. Whoever fits another chunk first says so here, and
// then looks what others have said. So one of them notices, before the one
// writes or the other goes on.
std::atomic<u32> g_fitted[3];

struct Chunk {
  bool known[3] = {false, false, false};   // 0 names, 1 levels, 2 expressions
  u32 first[3] = {0, 0, 0};
  u32 next[3] = {0, 0, 0};    // ids below this are defined, once known
  u32 pend[3] = {0, 0, 0};    // 1 + largest id referenced before the chunk defined any
  std::atomic<u32> from[3] = {0, 0, 0};   // 1 + first, before anything is written there
  std::atomic<u32> upto{0};   // where the rows end that its thread has claimed; exact once it is parsed
  Vec<Decl> decls;
  Vec<Task> tasks;
  Vec<u64> lets;              // (expression id << 32) | binder name, for each let
  Vec<u64> crefs;             // (expression id << 32) | name, for each constant row; literals: CREF_*
  u32 row_base = 0;           // expressions defined before this chunk
  Vec<u64> twins;                // two names with one hash
  Vec<u32> late;              // rows whose attributes wait for another chunk's
  u64 lines = 0;
  bool failed = false;
  bool bare = false;          // is there a block without recursors?
  bool quot = false;          // is there a safe quotient constant?
};

#if VEC_TEXT
// Four lines of five are applications, written like this:
//   {"app":{"arg":B,"fn":A},"ie":ID}
// and ID is the number after the last row's. So what stands between the second
// number of one line and the first of the next is known before it is read, and
// is at most 32 bytes long while ID has at most nine digits.
struct Between {
  static const u32 ID_MAX = 999999999;
  alignas(32) u8 s[64];
  vec::Text text, one;   // one: 1 where ID has its last digit
  u32 id = ID_MAX + 100;   // not set yet
  u32 last = 0;          // where that digit is
  u32 left = 0;          // how far it is from 9
  u32 len = 0;           // of the line's end
  u32 end = 0, all = 0;  // a bit for each byte of the line's end, and of all
#if VEC_LAYOUT
  vec::Text whole;       // and all bits of those bytes
#endif
  void set(u32 to) {
    u8 d[10];
    u32 n = 0;
    for (u32 v = to; v || !n; v /= 10) d[n++] = (u8)('0' + v % 10);
    memset(s, 0, sizeof s);
    memcpy(s, "},\"ie\":", 7);
    for (u32 i = 0; i < n; i++) s[7 + i] = d[n - 1 - i];
    memcpy(s + 7 + n, "}\n{\"app\":{\"arg\":", 16);
    id = to;
    last = 6 + n;
    left = 9 - to % 10;
    len = 9 + n;
    end = (1u << len) - 1;
    all = (u32)(((u64)1 << (23 + n)) - 1);
    u8 o[32] = {0};
#if VEC_LAYOUT
    memset(o, 255, 23 + n);
    whole = vec::text(o);
    memset(o, 0, 32);
#endif
    o[last] = 1;
    one = vec::text(o);
    text = vec::text(s);
  }
  FORCE_INLINE void next() {
    if (UNLIKELY(!left)) return carry();
    id++;
    left--;
    text = vec::add(text, one);
  }
  // The last digit is a 9. (In s it is still what it was after the last carry.)
  NOINLINE void carry() {
    u32 i = last;
    do s[i--] = '0'; while (i > 6 && s[i] == '9');
    if (i == 6) return set(id + 1);
    s[i]++;
    id++;
    left = 9;
    text = vec::text(s);
  }
  FORCE_INLINE void go_to(u32 to) {
    if (UNLIKELY(to - id > 8)) return set(to);
    while (id != to) next();
  }
};
#endif

struct Reader;

struct Worker {
  Arena arena{(size_t)1 << 20};   // strings, big literals, lists: lives as long as the store
  Reader* reader = nullptr;
  Vec<u8> buf;
  Vec<u8> sbuf;                   // decoded string
  Vec<u32> list;                  // scratch number list
  Vec<Decl> dtypes, dctors, drecs;
  Vec<u32> ext;
  Chunk* ck = nullptr;
  const u8* data_end = nullptr;   // end of the bytes read; zeros follow
  bool at_file_end = false;       // data_end is the end of the file
  int depth = 0;
  int within = 0;                 // how many objects the cursor is in, that of the row included
  double parsed_for = 0;          // seconds, if the file comes from a disk

  // ---- ids ----------------------------------------------------------------
  u32 cap(int kind) const { return kind == 0 ? G.name_cap : kind == 1 ? G.level_cap : G.node_cap; }

  // The file is too short for so many. But of rows there may be more than there
  // is room for here.
  [[noreturn]] NOINLINE void beyond(int kind) {
    if (kind == 2 && G.node_cap == ROWS_MAX) decline("too many expressions");
    bad();
  }
  FORCE_INLINE void ref(int kind, u64 id) {
    if (LIKELY(id < ck->next[kind])) return;
    ref_slow(kind, id);
  }
  NOINLINE void ref_slow(int kind, u64 id) {
    if (ck->known[kind]) bad();
    if (id >= cap(kind)) beyond(kind);
    if (id + 1 > ck->pend[kind]) ck->pend[kind] = (u32)(id + 1);
  }
  FORCE_INLINE void define(int kind, u64 id) {
    if (LIKELY(ck->known[kind] && id == ck->next[kind])) {
      if (UNLIKELY(id >= (kind == 2 ? claimed : cap(kind)))) more(kind, id);
      ck->next[kind] = (u32)id + 1;
      return;
    }
    define_slow(kind, id);
  }
  NOINLINE void more(int kind, u64 id) {
    if (id >= cap(kind)) beyond(kind);
    claim((u32)id);
    if (id >= claimed) bad();   // it is another chunk's
  }
  NOINLINE void define_slow(int kind, u64 id) {
    if (ck->known[kind]) bad();
    if (id >= cap(kind)) beyond(kind);
    if (ck->pend[kind] > id) bad();
    ck->known[kind] = true;
    ck->first[kind] = ck->next[kind] = (u32)id;
    if (kind == 2) {
      unfinished = (u32)id;
      more(kind, id);
    } else {
      ck->from[kind].store((u32)id + 1);
      if (id < g_fitted[kind].load()) bad();
    }
    ck->next[kind] = (u32)id + 1;
  }

  // Every row is written by one thread, whatever the file says: others look at it
  // while they read, and follow what it says. So a thread claims a few hundred
  // rows before it writes them. Two chunks of a file that is in order never claim
  // the same, but for this: a claim may reach beyond the chunk's last row. Then
  // the next chunk's thread waits for a moment until that is settled.
  //
  // Who begins says so (`from`, and then `starts`) and then looks at the claims
  // of the others. Who claims more says so (`upto`) and then looks if somebody
  // has begun. So of two that want the same row at least one notices.
  //
  // Names and levels need no claim: until the chunk is fitted, nobody looks at
  // more of them than a level's flags.
  u32 claimed = 0;      // the end of what this thread has claimed; 0: nothing yet
  u32 others_from = 0;  // where the first claim after this one's begins, as far as it knows
  u32 seen = 0;         // how many had begun then
  NOINLINE void claim(u32 row);
  u32 look_around(u32 row, bool begins);

  const u32* keep_list(const u32* v, size_t n) {
    u32* p = (u32*)arena.alloc((n + 1) * 4);
    p[0] = (u32)n;
    if (n) memcpy(p + 1, v, n * 4);
    return p;
  }
  // The levels of a constant, or the parameters of a declaration. Most share
  // theirs with many others, and equal lists are nearly always kept once.
  const u32* keep_once(const ListTable& table, const u32* us, size_t n) {
    u64 h = n;
    for (size_t i = 0; i < n; i++) h = (h ^ us[i]) * 0x9E3779B97F4A7C15ull, h ^= h >> 32;
    const u32* own = nullptr;
    for (u32 k = 0; k < ListTable::TRIES; k++) {
      std::atomic<const u32*>& s = table.slot[(h + k) & table.mask];
      const u32* p = s.load(std::memory_order_acquire);
      if (!p) {
        if (!own) own = keep_list(us, n);
        if (s.compare_exchange_strong(p, own, std::memory_order_acq_rel)) return own;
      }
      if (p[0] == n && (!n || memcmp(p + 1, us, n * 4) == 0)) return p;
    }
    return own ? own : keep_list(us, n);
  }
  const Str* keep_str(const u8* s, size_t n) {
    if (n > 0x3FFFFFFFu) decline("string too long");
    Str* p = (Str*)arena.alloc(4 + n + 1);
    p->len = (u32)n;
    if (n) memcpy(p->s, s, n);
    return p;
  }

  // ---- rows ---------------------------------------------------------------
  // A few rows are written, and their parts asked for; then they are finished
  // together. A part may be anywhere in the store, far from every cache, and
  // so the waiting for many of them goes on at the same time.
  static const u32 BATCH = 32;   // lines
  u32 unfinished = 0;            // the first row of the chunk that is not finished yet
  FORCE_INLINE void put(u64 ie, u32 w, u32 a, u32 b, u32 c) {
    define(2, ie);
    Row& n = G.nodes[row_at((u32)ie)];
    DCHECK(!get_field(n.w) && !get_field(n.a) && !get_field(n.b));   // nobody has written it
    put_field(n.a, a);
    put_field(n.b, b);
    put_field(n.c, c);
    put_field(n.w, w);
    const u32 tag = w & 15u;
    if (tag == T_APP || tag == T_LAM || tag == T_PI) {
      G.nodes.fetch(a);
      G.nodes.fetch(b);
    }
  }
  void finish_rows() {
    if (nfresh) index_names();
    if (!ck->known[2]) return;
    const u32 end = ck->next[2];
    finish_rows_to(G.nodes, row_at(unfinished), row_at(end), ck->late);
    unfinished = end;
  }
  // The same with the numbers of its parts in place of their places.
  void put_parts(u64 ie, u32 tag, u32 flags, u32 a, u32 b, u32 c) {
    const bool binder = tag == T_LAM || tag == T_PI;
    if (tag == T_APP || binder || tag == T_LET || tag == T_MDATA) a = row_at(a);
    if (tag == T_APP || binder || tag == T_LET) b = row_at(b);
    if (tag == T_LET || tag == T_PROJ) c = row_at(c);
    put(ie, tag | flags, a, b, c);
  }
  FORCE_INLINE void put_ptr(u64 ie, u32 w, const void* p, u32 c) {
    u64 v = (u64)(uintptr_t)p;
    put(ie, w, (u32)v, (u32)(v >> 32), c);
  }
  void put_const(u64 ie, u32 name, const u32* us, size_t n) {
    const u32* l = n ? keep_once(g_lists, us, n) : NO_LEVELS;
    u64 v = (u64)(uintptr_t)l;
    put(ie, T_CONST, name, (u32)v, (u32)(v >> 32));
    ck->crefs.push((ie << 32) | name);
  }
  void put_nat(u64 ie, const u8* digits, size_t n) {
    ck->crefs.push((ie << 32) | CREF_NAT);
    while (n > 1 && *digits == '0') { digits++; n--; }
    if (n <= 19) {
      u64 v = 0;
      for (size_t i = 0; i < n; i++) v = v * 10 + (u64)(digits[i] - '0');
      put(ie, T_NAT, (u32)v, (u32)(v >> 32), 0);
      return;
    }
    const BN* b = bn_from_decimal(arena, digits, n);
    if (bn_fits_u64(b)) {
      u64 v = bn_low(b);
      put(ie, T_NAT, (u32)v, (u32)(v >> 32), 0);
    } else {
      put_ptr(ie, T_NAT | F_X, b, 0);
    }
  }

  // ---- names ----------------------------------------------------------------
  // The index is far larger than any cache. So the names of a few lines are put
  // in together too, after their places have been asked for. What the entries
  // of other names say is not looked at: in a file that is not in order another
  // thread may be writing them.
  u32 nfresh = 0;
  u32 fresh_id[BATCH];
  u64 fresh_hash[BATCH];
  FORCE_INLINE void index_later(u32 id, u64 h) {
    if (id >= g_name_room) return;
    if (UNLIKELY(nfresh == BATCH)) index_names();
    __builtin_prefetch(&G.name_index[(u32)h & G.name_index_mask], 1);
    fresh_id[nfresh] = id;
    fresh_hash[nfresh++] = h;
  }
  NOINLINE void index_names() {
    for (u32 k = 0; k < nfresh; k++) {
      const u32 id = fresh_id[k];
      const u64 h = fresh_hash[k];
      for (u32 i = (u32)h, tries = 0;; i++, tries++) {
        u64* const place = &G.name_index[i & G.name_index_mask];
        u64 x = __atomic_load_n(place, __ATOMIC_ACQUIRE);
        if (!x && __atomic_compare_exchange_n(place, &x, name_mark(h, id), false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) break;
        if (x >> 32 == h >> 32) ck->twins.push((u64)id << 32 | ((u32)x - 1));
        if (UNLIKELY(tries == PLU_NAME_TRIES)) {
          g_name_index_bad.store(true, std::memory_order_relaxed);
          break;
        }
      }
    }
    nfresh = 0;
  }
  // The component is in the arena already.
  void put_name(u64 in, u32 pre, const u8* s, size_t n) {
    if (n > 0x3FFFFFFFu) decline("name too long");
    ref(0, pre);
    define(0, in);
    NameEnt& e = G.names[in];
    put_field(e.pre, pre);
    put_field(e.len_kind, (u32)n | (NK_STR << 30));
    put_field(e.str, s);
    index_later((u32)in, name_key_hash(pre, NK_STR, s, n, 0));
  }
  void put_name_num(u64 in, u32 pre, const u8* digits, size_t n) {
    ref(0, pre);
    define(0, in);
    NameEnt& e = G.names[in];
    put_field(e.pre, pre);
    if (n <= 19) {
      u64 v = 0;
      for (size_t i = 0; i < n; i++) v = v * 10 + (u64)(digits[i] - '0');
      put_field(e.len_kind, NK_NUM << 30);
      put_field(e.num, v);
      index_later((u32)in, name_key_hash(pre, NK_NUM, nullptr, 0, v));
    } else {
      const Str* k = keep_str(digits, n);
      put_field(e.len_kind, (u32)n | (NK_BIGNUM << 30));
      put_field(e.str, k->s);
      index_later((u32)in, name_key_hash(pre, NK_BIGNUM, k->s, n, 0));
    }
  }
  void put_level(u64 il, u32 kind, u32 a, u32 b) {
    define(1, il);
    LevelEnt& e = G.levels[il];
    put_field(e.kind, kind);
    put_field(e.a, a);
    put_field(e.b, b);
    put_field(G.level_flags[il], level_attrs(kind, a, b));
  }
  // LV_* of a level with these parts; 0 if not known yet.
  static u8 level_attrs(u32 kind, u32 a, u32 b) {
    switch (kind) {
      case L_SUCC: return get_field(G.level_flags[a]);
      case L_MAX: case L_IMAX: {
        u8 x = get_field(G.level_flags[a]), y = get_field(G.level_flags[b]);
        return (x & y & LV_READY) ? (u8)(x | y) : (u8)0;
      }
      case L_PARAM: return LV_PARAM | LV_READY;
      default: return LV_READY;
    }
  }

  // ---- the fast path --------------------------------------------------------
  bool fast_line(const u8*& pp);
  bool fast_ids(const u8*& p, u32& n);
  bool fast_decl(const u8*& pp);
#if VEC_TEXT
  Between between;
  u32 app_lines(const u8*& q, const u8* limit, u32 most);
#if VEC_LAYOUT
  bool binder_line(const u8*& q);
#endif
#endif

  // ---- the general parser ---------------------------------------------------
  const u8* p = nullptr;   // cursor
  const u8* e = nullptr;   // end of the line (the newline, or the end of the data)

  FORCE_INLINE u8 at() const { return p < e ? *p : 0; }
  FORCE_INLINE void ws() {
    while (p < e && (*p == 32 || *p == 9 || *p == 13)) p++;
  }
  void expect(u8 c) {
    if (at() != c) bad();
    p++;
  }

  // A JSON number that denotes a natural number: digits without a leading
  // zero, or "-0". Leaves the digits in [*ds, *ds + *dn).
  void nat_digits(const u8** ds, size_t* dn) {
    static const u8 ZERO[1] = {'0'};
    if (at() == '-') {
      if (p + 1 < e && p[1] == '0' && !(p + 2 < e && p[2] >= '0' && p[2] <= '9')) {
        p += 2;
        *ds = ZERO;
        *dn = 1;
        return;
      }
      bad();
    }
    const u8* s = p;
    while (p < e && *p >= '0' && *p <= '9') p++;
    if (p == s) bad();
    if (*s == '0' && p != s + 1) bad();
    if (at() == '.' || at() == 'e' || at() == 'E') odd();
    *ds = s;
    *dn = (size_t)(p - s);
  }
  // The same, as a saturating 64-bit value.
  u64 nat() {
    const u8* s;
    size_t n;
    nat_digits(&s, &n);
    if (n > 19) return ~(u64)0;
    u64 v = 0;
    for (size_t i = 0; i < n; i++) v = v * 10 + (u64)(s[i] - '0');
    return v;
  }
  u32 nat32() {   // saturating
    u64 v = nat();
    return v > 0xFFFFFFFFull ? 0xFFFFFFFFu : (u32)v;
  }
  u32 nat_mod32() {   // modulo 2^32, as Nat.toUInt32
    const u8* s;
    size_t n;
    nat_digits(&s, &n);
    u32 v = 0;
    for (size_t i = 0; i < n; i++) v = v * 10 + (u32)(s[i] - '0');
    return v;
  }
  u32 idref(int kind) {
    u64 v = nat();
    ref(kind, v);
    return (u32)v;
  }
  bool boolean() {
    if (e - p >= 4 && memcmp(p, "true", 4) == 0) { p += 4; return true; }
    if (e - p >= 5 && memcmp(p, "false", 5) == 0) { p += 5; return false; }
    bad();
  }

  // The closing quote of the string whose contents start at s.
  const u8* str_close(const u8* s) {
    for (;;) {
      if (s >= e) bad();
      u8 c = *s;
      if (c == '"') return s;
      if (c == '\\') {
        if (s + 1 >= e || s[1] < 32) bad();
        s += 2;
        continue;
      }
      if (c < 32) bad();
      s++;
    }
  }
  static int hexval(u8 c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
  }
  static int hex4(const u8* s, const u8* lim) {
    if (lim - s < 4) return -1;
    int v = 0;
    for (int i = 0; i < 4; i++) {
      int h = hexval(s[i]);
      if (h < 0) return -1;
      v = v * 16 + h;
    }
    return v;
  }
  void push_utf8(u32 c) {
    if (c < 0x80) {
      sbuf.push((u8)c);
    } else if (c < 0x800) {
      sbuf.push((u8)(0xC0 | (c >> 6)));
      sbuf.push((u8)(0x80 | (c & 0x3F)));
    } else if (c < 0x10000) {
      sbuf.push((u8)(0xE0 | (c >> 12)));
      sbuf.push((u8)(0x80 | ((c >> 6) & 0x3F)));
      sbuf.push((u8)(0x80 | (c & 0x3F)));
    } else {
      sbuf.push((u8)(0xF0 | (c >> 18)));
      sbuf.push((u8)(0x80 | ((c >> 12) & 0x3F)));
      sbuf.push((u8)(0x80 | ((c >> 6) & 0x3F)));
      sbuf.push((u8)(0x80 | (c & 0x3F)));
    }
  }
  // Decode the string body [s, t), which has escapes, into sbuf. False on a
  // bad escape, a lone surrogate or bytes that are not UTF-8.
  bool unescape(const u8* s, const u8* t) {
    sbuf.clear();
    while (s < t) {
      if (*s == '\\') {
        if (s + 1 >= t) return false;
        u8 d = s[1];
        if (d == 'u') {
          int u = hex4(s + 2, t);
          if (u < 0) return false;
          if (u < 0xD800 || u >= 0xE000) {
            push_utf8((u32)u);
            s += 6;
          } else if (u >= 0xDC00) {
            odd();
          } else {
            if (t - s < 12 || s[6] != '\\' || s[7] != 'u') odd();
            int u2 = hex4(s + 8, t);
            if (u2 < 0xDC00 || u2 >= 0xE000) odd();
            push_utf8(0x10000u + (((u32)u - 0xD800u) << 10) + ((u32)u2 - 0xDC00u));
            s += 12;
          }
        } else {
          u32 c;
          switch (d) {
            case '"': c = '"'; break;
            case '\\': c = '\\'; break;
            case '/': c = '/'; break;
            case 'b': c = 8; break;
            case 'f': c = 12; break;
            case 'n': c = 10; break;
            case 'r': c = 13; break;
            case 't': c = 9; break;
            default: return false;
          }
          sbuf.push((u8)c);
          s += 2;
        }
      } else {
        const u8* k = s + 1;
        while (k < t && *k != '\\') k++;
        if (!valid_utf8(s, (size_t)(k - s))) return false;
        sbuf.append(s, (size_t)(k - s));
        s = k;
      }
    }
    return true;
  }
  // A JSON string at the cursor. The result is valid until the next call.
  void string(const u8** s, size_t* n) {
    if (at() != '"') bad();
    const u8* b = p + 1;
    const u8* t = str_close(b);
    p = t + 1;
    if (memchr(b, '\\', (size_t)(t - b))) {
      if (!unescape(b, t)) bad();
      *s = sbuf.d ? sbuf.d : (const u8*)"";
      *n = sbuf.n;
    } else {
      if (!valid_utf8(b, (size_t)(t - b))) bad();
      *s = b;
      *n = (size_t)(t - b);
    }
  }
  bool string_is(const u8* s, size_t n, const char* lit) {
    size_t l = strlen(lit);
    return n == l && memcmp(s, lit, l) == 0;
  }

  // A member key at the cursor (which is at the opening quote), and the
  // colon after it.
  Key key() {
    const u8* b = p + 1;
    const u8* t = str_close(b);
    Key k = key_of(b, (size_t)(t - b));
    if (k == kUnknown && memchr(b, '\\', (size_t)(t - b))) {
      if (unescape(b, t)) k = key_of(sbuf.d, sbuf.n);
    }
    p = t + 1;
    ws();
    expect(':');
    ws();
    if (k == kUnknown) {
      if (within > 1) odd();
      bad();
    }
    return k;
  }

  // The members of an object whose '{' has been read. f(key) reads the value.
  template <class F> void members(F&& f) {
    bool want = true, any = false;
    within++;
    for (;;) {
      ws();
      u8 c = at();
      if (c == '}') {
        if (want && any) bad();
        p++;
        within--;
        return;
      }
      if (c == ',') {
        if (want) bad();
        want = true;
        p++;
        continue;
      }
      if (c != '"' || !want) bad();
      Key k = key();
      f(k);
      want = false;
      any = true;
    }
  }
  // The elements of a list at the cursor.
  template <class F> void elements(F&& f) {
    expect('[');
    bool want = true, any = false;
    for (;;) {
      ws();
      u8 c = at();
      if (c == ']') {
        if (want && any) bad();
        p++;
        return;
      }
      if (c == ',') {
        if (want) bad();
        want = true;
        p++;
        continue;
      }
      if (!want) bad();
      f();
      want = false;
      any = true;
    }
  }
  // A list of ids of one kind, appended to `list`.
  size_t id_list(int kind) {
    u32 start = list.n;
    elements([&] {
      u8 c = at();
      if (!((c >= '0' && c <= '9') || c == '-')) bad();
      list.push(idref(kind));
    });
    return list.n - start;
  }
  FORCE_INLINE void once(u32& seen, u32 bit) {
    if (seen & bit) bad();
    seen |= bit;
  }

  // Any JSON value with integers only, checked and skipped. In format 3.1 no
  // object may have a key twice, but for the header, which Lean 4.37 does not read.
  Vec<const Str*> keys;
  bool in_header = false;
  void new_key(u32 first, const u8* s, size_t n) {
    if (keys.n - first > 4000) decline("too many keys in an object");
    for (u32 i = first; i < keys.n; i++)
      if (keys[i]->len == n && memcmp(keys[i]->s, s, n) == 0) bad();
    keys.push(keep_str(s, n));
  }
  void skip_value() {
    if (++depth > 4000) decline("JSON nested too deeply");
    u8 c = at();
    if (c == '"') {
      const u8* s;
      size_t n;
      string(&s, &n);
    } else if (c == '[') {
      p++;
      ws();
      if (at() == ']') {
        p++;
      } else {
        for (;;) {
          skip_value();
          ws();
          if (at() == ',') { p++; ws(); continue; }
          if (at() == ']') { p++; break; }
          bad();
        }
      }
    } else if (c == '{') {
      p++;
      ws();
      if (at() == '}') {
        p++;
      } else {
        const u32 first = keys.n;
        for (;;) {
          const u8* s;
          size_t n;
          string(&s, &n);
          if (G.format < 32 && !in_header) new_key(first, s, n);
          ws();
          expect(':');
          ws();
          skip_value();
          ws();
          if (at() == ',') { p++; ws(); continue; }
          if (at() == '}') { p++; break; }
          bad();
        }
        keys.n = first;
      }
    } else if (c == 'n') {
      if (e - p < 4 || memcmp(p, "null", 4)) bad();
      p += 4;
    } else if (c == 't') {
      if (e - p < 4 || memcmp(p, "true", 4)) bad();
      p += 4;
    } else if (c == 'f') {
      if (e - p < 5 || memcmp(p, "false", 5)) bad();
      p += 5;
    } else {
      if (c == '-') p++;
      const u8* s = p;
      while (p < e && *p >= '0' && *p <= '9') p++;
      if (p == s) bad();
      if (*s == '0' && p != s + 1) bad();
      if (at() == '.' || at() == 'e' || at() == 'E') odd();
    }
    depth--;
  }

  u32 binder_info_value() {
    const u8* s;
    size_t n;
    if (at() != '"') bad();
    string(&s, &n);
    if (string_is(s, n, "default")) return 0;
    if (string_is(s, n, "implicit")) return 1;
    if (string_is(s, n, "strictImplicit")) return 2;
    if (string_is(s, n, "instImplicit")) return 3;
    bad();
  }

  // ---- payloads -------------------------------------------------------------
  enum Payload : u8 { P_NONE, P_NAME, P_LEVEL, P_EXPR, P_DECL, P_HEADER };
  struct Parsed {
    Payload pl = P_NONE;
    u32 tag = 0, a = 0, b = 0, c = 0, flags = 0;
    u32 lname = 0;           // let: binder name
    u32 nkind = 0;           // names: NK_STR or NK_NUM
    const u8* s = nullptr;   // string contents or digits (owned by sbuf or the line)
    size_t sn = 0;
    u32 list_at = 0, list_n = 0;
    bool copied = false;
  };
  // Strings needed after more parsing are copied to the arena first.
  void hold(Parsed& r) {
    const Str* k = keep_str(r.s, r.sn);
    r.s = k->s;
    r.copied = true;
  }

  void name_str(Parsed& r) {
    expect('{');
    u32 seen = 0;
    members([&](Key k) {
      if (k == kPre) { once(seen, 1); r.a = idref(0); }
      else if (k == kStr) { once(seen, 2); string(&r.s, &r.sn); hold(r); }
      else odd();
    });
    if (seen != 3) bad();
    r.pl = P_NAME;
    r.nkind = NK_STR;
  }
  void name_num(Parsed& r) {
    expect('{');
    u32 seen = 0;
    members([&](Key k) {
      if (k == kPre) { once(seen, 1); r.a = idref(0); }
      else if (k == kI) { once(seen, 2); nat_digits(&r.s, &r.sn); hold(r); }
      else odd();
    });
    if (seen != 3) bad();
    r.pl = P_NAME;
    r.nkind = NK_NUM;
  }
  void expr_app(Parsed& r) {
    expect('{');
    u32 seen = 0;
    members([&](Key k) {
      if (k == kArg) { once(seen, 1); r.b = idref(2); }
      else if (k == kFn) { once(seen, 2); r.a = idref(2); }
      else odd();
    });
    if (seen != 3) bad();
    r.pl = P_EXPR;
    r.tag = T_APP;
  }
  void expr_binder(Parsed& r, u32 tag) {
    expect('{');
    u32 seen = 0, bi = 0, name = 0;
    members([&](Key k) {
      if (k == kBinderInfo) { once(seen, 1); bi = binder_info_value(); }
      else if (k == kBody) { once(seen, 2); r.b = idref(2); }
      else if (k == kName) { once(seen, 4); name = idref(0); }
      else if (k == kType) { once(seen, 8); r.a = idref(2); }
      else odd();
    });
    if (seen != 15) bad();
    r.c = name | (bi << 30);
    r.pl = P_EXPR;
    r.tag = tag;
  }
  void expr_let(Parsed& r) {
    expect('{');
    u32 seen = 0;
    members([&](Key k) {
      if (k == kBody) { once(seen, 1); r.c = idref(2); }
      else if (k == kName) { once(seen, 2); r.lname = idref(0); }
      else if (k == kNondep) { once(seen, 4); r.flags = boolean() ? F_X : 0; }
      else if (k == kType) { once(seen, 8); r.a = idref(2); }
      else if (k == kValue) { once(seen, 16); r.b = idref(2); }
      else odd();
    });
    if (seen != 31) bad();
    r.pl = P_EXPR;
    r.tag = T_LET;
  }
  void expr_const(Parsed& r) {
    expect('{');
    u32 seen = 0;
    r.list_at = list.n;
    members([&](Key k) {
      if (k == kName) { once(seen, 1); r.a = idref(0); }
      else if (k == kUs) { once(seen, 2); r.list_at = list.n; r.list_n = (u32)id_list(1); }
      else odd();
    });
    if (seen != 3) bad();
    r.pl = P_EXPR;
    r.tag = T_CONST;
  }
  void expr_proj(Parsed& r) {
    expect('{');
    u32 seen = 0;
    members([&](Key k) {
      if (k == kIdx) { once(seen, 1); r.b = nat32(); }
      else if (k == kStruct) { once(seen, 2); r.c = idref(2); }
      else if (k == kTypeName) { once(seen, 4); r.a = idref(0); }
      else odd();
    });
    if (seen != 7) bad();
    r.pl = P_EXPR;
    r.tag = T_PROJ;
  }
  void expr_mdata(Parsed& r) {
    expect('{');
    u32 seen = 0;
    members([&](Key k) {
      if (k == kData) {
        once(seen, 1);
        if (at() != '{') bad();
        skip_value();
      } else if (k == kExpr) {
        once(seen, 2);
        r.a = idref(2);
      } else {
        odd();
      }
    });
    if (seen != 3) bad();
    r.pl = P_EXPR;
    r.tag = T_MDATA;
  }

  // ---- declarations ---------------------------------------------------------
  struct D {
    Decl d;
    u32 seen = 0;
    u32 all_at = 0, all_n = 0, lps_at = 0, lps_n = 0, ctors_at = 0, ctors_n = 0, rules_at = 0,
        rules_n = 0;
    D() {
      memset((void*)&d, 0, sizeof d);
      d.value = NONE;
    }
  };
  enum : u32 {
    S_NAME = 1, S_LPS = 2, S_TYPE = 4, S_VALUE = 8, S_ALL = 16, S_UNSAFE = 32, S_HINTS = 64,
    S_SAFETY = 128, S_KIND = 256, S_CTORS = 512, S_ISREC = 1 << 10, S_NIDX = 1 << 11,
    S_NNESTED = 1 << 12, S_NPARAMS = 1 << 13, S_REFL = 1 << 14, S_IMPRED = 1 << 15, S_ISK = 1 << 16,
    S_PROJS = 1 << 17, S_ETA = 1 << 18, S_LARGE = 1 << 19, S_CIDX = 1 << 20, S_INDUCT = 1 << 21,
    S_NFIELDS = 1 << 22, S_K = 1 << 23, S_NMINORS = 1 << 24, S_NMOTIVES = 1 << 25, S_RULES = 1 << 26
  };
  // Fields every declaration shares. True if the key was one of them.
  bool common(D& x, Key k) {
    if (k == kName) { once(x.seen, S_NAME); x.d.name = idref(0); return true; }
    if (k == kType) { once(x.seen, S_TYPE); x.d.type = row_at(idref(2)); return true; }
    if (k == kLevelParams) {
      once(x.seen, S_LPS);
      x.lps_at = list.n;
      x.lps_n = (u32)id_list(0);
      return true;
    }
    return false;
  }
  void finish_lps(D& x) {
    x.d.nlp = x.lps_n;
    x.d.lps = keep_once(g_params, list.d + x.lps_at, x.lps_n) + 1;
  }
  void hints(D& x) {
    if (at() == '"') {
      const u8* s;
      size_t n;
      string(&s, &n);
      if (string_is(s, n, "abbrev")) x.d.hint = HINT_ABBREV;
      else if (string_is(s, n, "opaque")) x.d.hint = HINT_OPAQUE;
      else bad();
    } else if (at() == '{') {
      p++;
      ws();
      if (at() != '"') bad();
      const u8* b = p + 1;
      const u8* t = str_close(b);
      Key k = key_of(b, (size_t)(t - b));
      if (k == kUnknown && memchr(b, '\\', (size_t)(t - b)) && unescape(b, t)) k = key_of(sbuf.d, sbuf.n);
      if (k != kRegular) odd();
      p = t + 1;
      ws();
      expect(':');
      ws();
      x.d.hint = HINT_REGULAR;
      x.d.height = nat_mod32();
      ws();
      if (at() == ',') odd();
      expect('}');
    } else {
      bad();
    }
  }
  void decl_axiom() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      if (k == kIsUnsafe) { once(x.seen, S_UNSAFE); x.d.safety = boolean() ? UNSAFE : SAFE; }
      else odd();
    });
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_UNSAFE)) bad();
    x.d.kind = DK_AXIOM;
    finish_lps(x);
    emit_single(x.d);
  }
  void decl_def() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      if (k == kValue) { once(x.seen, S_VALUE); x.d.value = row_at(idref(2)); }
      else if (k == kAll) { once(x.seen, S_ALL); x.all_at = list.n; x.all_n = (u32)id_list(0); }
      else if (k == kHints) { once(x.seen, S_HINTS); hints(x); }
      else if (k == kSafety) {
        once(x.seen, S_SAFETY);
        const u8* s;
        size_t n;
        string(&s, &n);
        if (string_is(s, n, "safe")) x.d.safety = SAFE;
        else if (string_is(s, n, "unsafe")) x.d.safety = UNSAFE;
        else if (string_is(s, n, "partial")) x.d.safety = PARTIAL;
        else bad();
      } else {
        odd();
      }
    });
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_VALUE | S_ALL | S_HINTS | S_SAFETY)) bad();
    x.d.kind = DK_DEF;
    finish_lps(x);
    x.d.ext = keep_list(list.d + x.all_at, x.all_n);
    emit_single(x.d);
  }
  void decl_thm() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      if (k == kValue) { once(x.seen, S_VALUE); x.d.value = row_at(idref(2)); }
      else if (k == kAll) { once(x.seen, S_ALL); x.all_at = list.n; x.all_n = (u32)id_list(0); }
      else odd();
    });
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_VALUE | S_ALL)) bad();
    x.d.kind = DK_THM;
    finish_lps(x);
    x.d.ext = keep_list(list.d + x.all_at, x.all_n);
    emit_single(x.d);
  }
  void decl_opaque() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      if (k == kValue) { once(x.seen, S_VALUE); x.d.value = row_at(idref(2)); }
      else if (k == kAll) { once(x.seen, S_ALL); x.all_at = list.n; x.all_n = (u32)id_list(0); }
      else if (k == kIsUnsafe) { once(x.seen, S_UNSAFE); x.d.safety = boolean() ? UNSAFE : SAFE; }
      else odd();
    });
    if (G.format < 32) x.seen |= S_UNSAFE;   // early exporters left it out where it was false
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_VALUE | S_ALL | S_UNSAFE)) bad();
    x.d.kind = DK_OPAQUE;
    finish_lps(x);
    x.d.ext = keep_list(list.d + x.all_at, x.all_n);
    emit_single(x.d);
  }
  void decl_quot() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      if (k == kKind) {
        once(x.seen, S_KIND);
        const u8* s;
        size_t n;
        string(&s, &n);
        if (string_is(s, n, "type")) x.d.n1 = QK_TYPE;
        else if (string_is(s, n, "ctor")) x.d.n1 = QK_CTOR;
        else if (string_is(s, n, "lift")) x.d.n1 = QK_LIFT;
        else if (string_is(s, n, "ind")) x.d.n1 = QK_IND;
        else bad();
      } else {
        odd();
      }
    });
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_KIND)) bad();
    x.d.kind = DK_QUOT;
    finish_lps(x);
    emit_single(x.d);
  }
  void ind_type() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      switch (k) {
        case kAll: once(x.seen, S_ALL); x.all_at = list.n; x.all_n = (u32)id_list(0); break;
        case kCtors: once(x.seen, S_CTORS); x.ctors_at = list.n; x.ctors_n = (u32)id_list(0); break;
        case kIsRec: once(x.seen, S_ISREC); if (boolean()) x.d.flags |= IF_REC; break;
        case kIsUnsafe: once(x.seen, S_UNSAFE); x.d.safety = boolean() ? UNSAFE : SAFE; break;
        case kNumIndices: once(x.seen, S_NIDX); x.d.n2 = nat32(); break;
        case kNumNested: once(x.seen, S_NNESTED); x.d.n3 = nat32(); break;
        case kNumParams: once(x.seen, S_NPARAMS); x.d.n1 = nat32(); break;
        case kIsReflexive:
          if (G.format != 31) bad();
          once(x.seen, S_REFL);
          if (boolean()) x.d.flags |= IF_REFLEXIVE;
          break;
        case kIsImpredicative:
          if (G.format != 32) odd();
          once(x.seen, S_IMPRED);
          if (boolean()) x.d.flags |= IF_IMPREDICATIVE;
          break;
        case kIsK:
          if (G.format != 32) odd();
          once(x.seen, S_ISK);
          if (boolean()) x.d.flags |= IF_K;
          break;
        case kHasProjections:
          if (G.format != 32) odd();
          once(x.seen, S_PROJS);
          if (boolean()) x.d.flags |= IF_PROJECTIONS;
          break;
        case kHasEta:
          if (G.format != 32) odd();
          once(x.seen, S_ETA);
          if (boolean()) x.d.flags |= IF_ETA;
          break;
        case kHasLargeElim:
          if (G.format != 32) odd();
          once(x.seen, S_LARGE);
          if (boolean()) x.d.flags |= IF_LARGE_ELIM;
          break;
        default: odd();
      }
    });
    u32 need = S_NAME | S_LPS | S_TYPE | S_ALL | S_CTORS | S_ISREC | S_UNSAFE | S_NIDX | S_NNESTED |
               S_NPARAMS;
    need |= G.format == 32 ? (S_IMPRED | S_ISK | S_PROJS | S_ETA | S_LARGE) : S_REFL;
    if (x.seen != need) bad();
    x.d.kind = DK_INDUCT;
    finish_lps(x);
    ext.clear();
    ext.push(x.all_n);
    ext.append(list.d + x.all_at, x.all_n);
    ext.push(x.ctors_n);
    ext.append(list.d + x.ctors_at, x.ctors_n);
    u32* k = (u32*)arena.alloc((size_t)ext.n * 4);
    memcpy(k, ext.d, (size_t)ext.n * 4);
    x.d.ext = k;
    dtypes.push(x.d);
  }
  void ind_ctor() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      switch (k) {
        case kIsUnsafe: once(x.seen, S_UNSAFE); x.d.safety = boolean() ? UNSAFE : SAFE; break;
        case kNumFields: once(x.seen, S_NFIELDS); x.d.n4 = nat32(); break;
        case kNumParams: once(x.seen, S_NPARAMS); x.d.n3 = nat32(); break;
        case kCidx: once(x.seen, S_CIDX); x.d.n2 = nat32(); break;
        case kInduct: once(x.seen, S_INDUCT); x.d.n1 = idref(0); break;
        default: odd();
      }
    });
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_UNSAFE | S_NFIELDS | S_NPARAMS | S_CIDX | S_INDUCT)) bad();
    x.d.kind = DK_CTOR;
    finish_lps(x);
    dctors.push(x.d);
  }
  void rec_rule() {
    expect('{');
    u32 seen = 0, ctor = 0, nf = 0, rhs = 0;
    members([&](Key k) {
      if (k == kCtor) { once(seen, 1); ctor = idref(0); }
      else if (k == kNfields) { once(seen, 2); nf = nat32(); }
      else if (k == kRhs) { once(seen, 4); rhs = row_at(idref(2)); }
      else odd();
    });
    if (seen != 7) bad();
    list.push(ctor);
    list.push(nf);
    list.push(rhs);
  }
  void ind_rec() {
    D x;
    expect('{');
    members([&](Key k) {
      if (common(x, k)) return;
      switch (k) {
        case kAll: once(x.seen, S_ALL); x.all_at = list.n; x.all_n = (u32)id_list(0); break;
        case kIsUnsafe: once(x.seen, S_UNSAFE); x.d.safety = boolean() ? UNSAFE : SAFE; break;
        case kK: once(x.seen, S_K); if (boolean()) x.d.flags |= RF_K; break;
        case kNumIndices: once(x.seen, S_NIDX); x.d.n2 = nat32(); break;
        case kNumMinors: once(x.seen, S_NMINORS); x.d.n4 = nat32(); break;
        case kNumMotives: once(x.seen, S_NMOTIVES); x.d.n3 = nat32(); break;
        case kNumParams: once(x.seen, S_NPARAMS); x.d.n1 = nat32(); break;
        case kRules:
          once(x.seen, S_RULES);
          x.rules_at = list.n;
          elements([&] {
            if (at() != '{') bad();
            rec_rule();
          });
          x.rules_n = (list.n - x.rules_at) / 3;
          break;
        default: odd();
      }
    });
    if (x.seen != (S_NAME | S_LPS | S_TYPE | S_ALL | S_UNSAFE | S_K | S_NIDX | S_NMINORS | S_NMOTIVES |
                   S_NPARAMS | S_RULES))
      bad();
    x.d.kind = DK_REC;
    finish_lps(x);
    ext.clear();
    ext.push(x.all_n);
    ext.append(list.d + x.all_at, x.all_n);
    ext.push(x.rules_n);
    ext.append(list.d + x.rules_at, (size_t)x.rules_n * 3);
    u32* k = (u32*)arena.alloc((size_t)ext.n * 4);
    memcpy(k, ext.d, (size_t)ext.n * 4);
    x.d.ext = k;
    drecs.push(x.d);
  }
  void decl_inductive() {
    expect('{');
    u32 seen = 0;
    dtypes.clear();
    dctors.clear();
    drecs.clear();
    members([&](Key k) {
      if (k == kTypes) {
        once(seen, 1);
        elements([&] {
          if (at() != '{') bad();
          ind_type();
        });
      } else if (k == kCtors) {
        once(seen, 2);
        elements([&] {
          if (at() != '{') bad();
          ind_ctor();
        });
      } else if (k == kRecs) {
        once(seen, 4);
        elements([&] {
          if (at() != '{') bad();
          ind_rec();
        });
      } else {
        odd();
      }
    });
    if (seen != 7) bad();
    Task t;
    t.first = ck->decls.n;
    t.ntypes = dtypes.n;
    t.nctors = dctors.n;
    t.nrecs = drecs.n;
    ck->bare |= !drecs.n;
    t.kind = TK_INDUCT;
    t.rows_end = ck->known[2] ? ck->next[2] : NONE;
    u32 task = ck->tasks.n;
    for (u32 i = 0; i < dtypes.n; i++) { dtypes[i].task = task; ck->decls.push(dtypes[i]); }
    for (u32 i = 0; i < dctors.n; i++) { dctors[i].task = task; ck->decls.push(dctors[i]); }
    for (u32 i = 0; i < drecs.n; i++) { drecs[i].task = task; ck->decls.push(drecs[i]); }
    ck->tasks.push(t);
  }
  void emit_single(Decl& d) {
    Task t;
    t.first = ck->decls.n;
    t.ntypes = t.nctors = t.nrecs = 0;
    t.kind = TK_DECL;
    t.rows_end = ck->known[2] ? ck->next[2] : NONE;
    d.task = ck->tasks.n;
    ck->quot |= d.kind == DK_QUOT && d.safety == SAFE;
    ck->decls.push(d);
    ck->tasks.push(t);
  }

  // ---- one line, general form ------------------------------------------------
  // The line is [b, e). Returns true if it was the meta header.
  bool general_line(const u8* b, const u8* end) {
    p = b;
    e = end;
    depth = within = 0;
    list.clear();
    ws();
    expect('{');
    int idx_kind = 0;   // 1 in, 2 il, 3 ie
    u64 idx = 0;
    Parsed r;
    members([&](Key k) {
      switch (k) {
        case kIn: case kIl: case kIe:
          if (idx_kind) bad();
          idx = nat();
          idx_kind = k == kIn ? 1 : k == kIl ? 2 : 3;
          return;
        default: break;
      }
      if (r.pl != P_NONE) bad();
      switch (k) {
        case kBvar: {
          u64 v = nat();
          r.a = v > 0xFFFFFFFFull ? 0xFFFFFFFFu : (u32)v;
          r.pl = P_EXPR;
          r.tag = T_BVAR;
          break;
        }
        case kSort: r.a = idref(1); r.pl = P_EXPR; r.tag = T_SORT; break;
        case kSucc: r.a = idref(1); r.pl = P_LEVEL; r.tag = L_SUCC; break;
        case kParam: r.a = idref(0); r.pl = P_LEVEL; r.tag = L_PARAM; break;
        case kMax: case kImax: {
          u32 at0 = list.n;
          if (id_list(1) != 2) bad();
          r.a = list[at0];
          r.b = list[at0 + 1];
          r.pl = P_LEVEL;
          r.tag = k == kMax ? L_MAX : L_IMAX;
          break;
        }
        case kStr: name_str(r); break;
        case kNum: name_num(r); break;
        case kApp: expr_app(r); break;
        case kLam: expr_binder(r, T_LAM); break;
        case kForallE: expr_binder(r, T_PI); break;
        case kLetE: expr_let(r); break;
        case kConst: expr_const(r); break;
        case kProj: expr_proj(r); break;
        case kMdata: expr_mdata(r); break;
        case kNatVal: {
          // a quoted decimal; with escapes it is decoded first
          if (at() != '"') bad();
          string(&r.s, &r.sn);
          Vec<u8> digits;   // Lean 4.37 allows an underscore between two of them
          for (size_t i = 0; i < r.sn; i++) {
            if (r.s[i] >= '0' && r.s[i] <= '9') digits.push(r.s[i]);
            else if (r.s[i] != '_' || G.format >= 32 || !i || i + 1 == r.sn || r.s[i - 1] == '_') bad();
          }
          if (!digits.n) bad();
          r.s = digits.d;
          r.sn = digits.n;
          hold(r);
          r.pl = P_EXPR;
          r.tag = T_NAT;
          break;
        }
        case kStrVal:
          string(&r.s, &r.sn);
          hold(r);
          r.pl = P_EXPR;
          r.tag = T_STR;
          break;
        case kByteArrayVal: {
          if (G.format != 32) bad();
          string(&r.s, &r.sn);
          if (r.sn % 2) bad();
          Str* k2 = (Str*)arena.alloc(4 + r.sn / 2 + 1);
          k2->len = (u32)(r.sn / 2);
          for (size_t i = 0; i < r.sn; i += 2) {
            u8 h = r.s[i], l = r.s[i + 1];
            int hv = (h >= '0' && h <= '9') ? h - '0' : (h >= 'a' && h <= 'f') ? h - 'a' + 10 : -1;
            int lv = (l >= '0' && l <= '9') ? l - '0' : (l >= 'a' && l <= 'f') ? l - 'a' + 10 : -1;
            if (hv < 0 || lv < 0) bad();
            k2->s[i / 2] = (u8)(hv * 16 + lv);
          }
          r.s = (const u8*)k2;
          r.pl = P_EXPR;
          r.tag = T_BYTES;
          break;
        }
        case kAxiom: decl_axiom(); r.pl = P_DECL; break;
        case kDef: decl_def(); r.pl = P_DECL; break;
        case kThm: decl_thm(); r.pl = P_DECL; break;
        case kOpaque: decl_opaque(); r.pl = P_DECL; break;
        case kQuot: decl_quot(); r.pl = P_DECL; break;
        case kInductive: decl_inductive(); r.pl = P_DECL; break;
        case kMeta:
          if (at() != '{') bad();
          in_header = true;
          skip_value();
          in_header = false;
          r.pl = P_HEADER;
          break;
        default: bad();
      }
    });
    ws();
    if (p != e) bad();
    switch (r.pl) {
      case P_NAME:
        if (idx_kind != 1) bad();
        if (r.nkind == NK_STR) {
          put_name(idx, r.a, r.s, r.sn);
        } else {
          put_name_num(idx, r.a, r.s, r.sn);
        }
        return false;
      case P_LEVEL:
        if (idx_kind != 2) bad();
        put_level(idx, r.tag, r.a, r.b);
        return false;
      case P_EXPR:
        if (idx_kind != 3) bad();
        switch (r.tag) {
          case T_CONST: put_const(idx, r.a, list.d + r.list_at, r.list_n); break;
          case T_NAT: put_nat(idx, r.s, r.sn); break;
          case T_STR:
            put_ptr(idx, T_STR, (const void*)(r.s - 4), 0);
            ck->crefs.push(((u64)idx << 32) | CREF_STR);
            break;
          case T_BYTES:
            put_ptr(idx, T_BYTES, (const void*)r.s, 0);
            ck->crefs.push(((u64)idx << 32) | CREF_BYTES);
            break;
          default:
            put_parts(idx, r.tag, r.flags, r.a, r.b, r.c);
            if (r.tag == T_LET) ck->lets.push(((u64)idx << 32) | r.lname);
            break;
        }
        return false;
      case P_DECL:
        if (idx_kind != 0) bad();
        return false;
      case P_HEADER:
        if (idx_kind != 0) bad();
        return true;
      default:
        bad();
    }
  }

  // ---- a whole chunk ---------------------------------------------------------
  void parse(const u8* begin, const u8* limit, bool first_chunk);
};

// ---------------------------------------------------------------------------
// The fast path: rows exactly as lean4export writes them.

constexpr u64 lit_val(const char* s, size_t n, size_t off) {
  u64 v = 0;
  for (size_t i = 0; i < 8 && off + i < n; i++) v |= (u64)(u8)s[off + i] << (8 * i);
  return v;
}
constexpr u64 lit_mask(size_t n, size_t off) {
  size_t k = n > off ? (n - off < 8 ? n - off : 8) : 0;
  return k == 8 ? ~(u64)0 : (((u64)1 << (8 * k)) - 1);
}
// Up to eight letters as a word; it is a constant whatever the compiler does.
template <char... C> constexpr u64 word_of() {
  u64 v = 0;
  u32 i = 0;
  ((v |= (u64)(u8)C << (8 * i++)), ...);
  return v;
}
template <char... C> inline constexpr u64 lit_val_now = word_of<C...>();
// A string literal of at most 32 bytes as four masked words, compared with
// unaligned loads. The buffer is padded, so reading past the data is safe.
struct Lit {
  u64 v[4];
  u64 m[4];
  u32 n;
};
template <size_t N> constexpr Lit make_lit(const char (&s)[N]) {
  Lit l{};
  l.n = (u32)(N - 1);
  for (size_t w = 0; w < 4; w++) {
    l.v[w] = lit_val(s, N - 1, w * 8);
    l.m[w] = lit_mask(N - 1, w * 8);
  }
  return l;
}
template <Lit L> FORCE_INLINE bool eq_lit(const u8* p) {
  if ((load64(p) & L.m[0]) != L.v[0]) return false;
  if constexpr (L.n > 8) {
    if ((load64(p + 8) & L.m[1]) != L.v[1]) return false;
  }
  if constexpr (L.n > 16) {
    if ((load64(p + 16) & L.m[2]) != L.v[2]) return false;
  }
  if constexpr (L.n > 24) {
    if ((load64(p + 24) & L.m[3]) != L.v[3]) return false;
  }
  return true;
}
#define EQ(p, s) eq_lit<make_lit(s)>(p)
#define EQ8(p, s) EQ(p, s)
#define EQ16(p, s) EQ(p, s)
#define EQ24(p, s) EQ(p, s)
#define SKIP(s) (p += sizeof(s) - 1)

// The value of eight digits, the first in the lowest byte, each as 0 to 9.
FORCE_INLINE u32 eight_digits(u64 x) {
  const u64 one = 0x000000FF000000FFull;
  x = x * 10 + (x >> 8);   // four pairs, in every second byte
  return (u32)(((x & one) * 0x000F424000000064ull + ((x >> 16) & one) * 0x0000271000000001ull) >> 32);
}

// A JSON natural number of at most ten digits, no leading zero. How many digits
// there are is found without a branch: it cannot be foretold.
FORCE_INLINE bool fast_num(const u8*& p, u32& out) {
  const u64 x = load64(p) ^ 0x3030303030303030ull;   // a digit becomes its value
  // The top bit of every byte that is no digit, up to the first of them.
  const u64 no = ((x + 0x7676767676767676ull) | x) & 0x8080808080808080ull;
  const u32 bits = (no ? (u32)__builtin_ctzll(no) : 64u) & ~7u;   // eight for each digit
  if (UNLIKELY(bits == 0)) return false;
  if (UNLIKELY(!(x & 0xFF)) && bits != 8) return false;
  const u32 v = eight_digits(x << (64 - bits));
  p += bits >> 3;
  u32 d = (u32)*p - '0';
  if (LIKELY(d > 9)) {
    out = v;
    return true;
  }
  // A ninth digit, and perhaps a tenth.
  u64 w = (u64)v * 10 + d;
  d = (u32)*++p - '0';
  if (d <= 9) {
    w = w * 10 + d;
    if ((u32)*++p - '0' <= 9 || w > 0xFFFFFFFFull) return false;
  }
  out = (u32)w;
  return true;
}

// The binder annotation and the comma after it; p is after `"binderInfo":`.
FORCE_INLINE bool fast_binfo(const u8*& p, u32& bi) {
  if (EQ16(p, "\"default\",")) { p += 10; bi = 0; return true; }
  if (EQ16(p, "\"implicit\",")) { p += 11; bi = 1; return true; }
  if (EQ16(p, "\"instImplicit\",")) { p += 15; bi = 3; return true; }
  if (EQ24(p, "\"strictImplicit\",")) { p += 17; bi = 2; return true; }
  return false;
}

// Tries the row at pp. On success the row is stored and pp moves past its
// newline. On failure nothing has been done.
FORCE_INLINE bool Worker::fast_line(const u8*& pp) {
  const u8* p = pp;
  u32 a, b, c, ie;
#define END_ROW()                                                              \
  do {                                                                         \
    if (p[0] != '}') return false;                                             \
    if (p[1] == '\n') p += 2;                                                  \
    else if (p + 1 == data_end && at_file_end) p += 1;                         \
    else return false;                                                         \
  } while (0)
#define END_ROW2()                                                             \
  do {                                                                         \
    if (p[0] != '}' || p[1] != '}') return false;                              \
    if (p[2] == '\n') p += 3;                                                  \
    else if (p + 2 == data_end && at_file_end) p += 2;                         \
    else return false;                                                         \
  } while (0)
  if (EQ8(p, "{\"app\":{")) {
    p += 8;
    if (!EQ8(p, "\"arg\":")) return false;
    SKIP("\"arg\":");
    if (!fast_num(p, b)) return false;
    if (!EQ8(p, ",\"fn\":")) return false;
    SKIP(",\"fn\":");
    if (!fast_num(p, a)) return false;
    if (!EQ8(p, "},\"ie\":")) return false;
    SKIP("},\"ie\":");
    if (!fast_num(p, ie)) return false;
    END_ROW();
    ref(2, a);
    ref(2, b);
    put(ie, T_APP, row_at(a), row_at(b), 0);
    pp = p;
    return true;
  }
  if (EQ8(p, "{\"ie\":")) {
    SKIP("{\"ie\":");
    if (!fast_num(p, ie)) return false;
    if (EQ8(p, ",\"lam\":{")) {
      p += 8;
      u32 bi;
      if (!EQ16(p, "\"binderInfo\":")) return false;
      SKIP("\"binderInfo\":");
      if (!fast_binfo(p, bi)) return false;
      if (!EQ8(p, "\"body\":")) return false;
      SKIP("\"body\":");
      if (!fast_num(p, b)) return false;
      if (!EQ8(p, ",\"name\":")) return false;
      SKIP(",\"name\":");
      if (!fast_num(p, c)) return false;
      if (!EQ8(p, ",\"type\":")) return false;
      SKIP(",\"type\":");
      if (!fast_num(p, a)) return false;
      END_ROW2();
      ref(2, a);
      ref(2, b);
      ref(0, c);
      put(ie, T_LAM, row_at(a), row_at(b), c | (bi << 30));
      pp = p;
      return true;
    }
    if (EQ8(p, ",\"sort\":")) {
      p += 8;
      if (!fast_num(p, a)) return false;
      END_ROW();
      ref(1, a);
      put(ie, T_SORT, a, 0, 0);
      pp = p;
      return true;
    }
    if (EQ16(p, ",\"proj\":{\"idx\":")) {
      SKIP(",\"proj\":{\"idx\":");
      if (!fast_num(p, b)) return false;
      if (!EQ16(p, ",\"struct\":")) return false;
      SKIP(",\"struct\":");
      if (!fast_num(p, c)) return false;
      if (!EQ16(p, ",\"typeName\":")) return false;
      SKIP(",\"typeName\":");
      if (!fast_num(p, a)) return false;
      END_ROW2();
      ref(0, a);
      ref(2, c);
      put(ie, T_PROJ, a, b, row_at(c));
      pp = p;
      return true;
    }
    if (EQ16(p, ",\"letE\":{\"body\":")) {
      SKIP(",\"letE\":{\"body\":");
      u32 body, name, type, value, nd;
      if (!fast_num(p, body)) return false;
      if (!EQ8(p, ",\"name\":")) return false;
      SKIP(",\"name\":");
      if (!fast_num(p, name)) return false;
      if (EQ16(p, ",\"nondep\":false,")) { SKIP(",\"nondep\":false,"); nd = 0; }
      else if (EQ16(p, ",\"nondep\":true,")) { SKIP(",\"nondep\":true,"); nd = F_X; }
      else return false;
      if (!EQ8(p, "\"type\":")) return false;
      SKIP("\"type\":");
      if (!fast_num(p, type)) return false;
      if (!EQ16(p, ",\"value\":")) return false;
      SKIP(",\"value\":");
      if (!fast_num(p, value)) return false;
      END_ROW2();
      ref(2, body);
      ref(0, name);
      ref(2, type);
      ref(2, value);
      put(ie, T_LET | nd, row_at(type), row_at(value), row_at(body));
      ck->lets.push(((u64)ie << 32) | name);
      pp = p;
      return true;
    }
    if (EQ16(p, ",\"natVal\":\"")) {
      SKIP(",\"natVal\":\"");
      const u8* s = p;
      while ((u32)*p - '0' <= 9) p++;
      if (p == s || p[0] != '"') return false;
      size_t n = (size_t)(p - s);
      p++;
      END_ROW();
      put_nat(ie, s, n);
      pp = p;
      return true;
    }
    if (EQ16(p, ",\"strVal\":\"")) {
      SKIP(",\"strVal\":\"");
      const u8* s = p;
      // plain ASCII without escapes only
      for (;;) {
        u8 ch = *p;
        if (ch == '"') break;
        if (ch < 32 || ch == '\\' || ch >= 0x80) return false;
        p++;
      }
      size_t n = (size_t)(p - s);
      p++;
      END_ROW();
      put_ptr(ie, T_STR, keep_str(s, n), 0);
      ck->crefs.push(((u64)ie << 32) | CREF_STR);
      pp = p;
      return true;
    }
    return false;
  }
  if (EQ16(p, "{\"const\":{\"name\":")) {
    SKIP("{\"const\":{\"name\":");
    if (!fast_num(p, a)) return false;
    if (!EQ8(p, ",\"us\":[")) return false;
    SKIP(",\"us\":[");
    u32 us[8];
    u32 n = 0;
    if (*p == ']') {
      p++;
    } else {
      for (;;) {
        if (n == 8) return false;
        if (!fast_num(p, us[n])) return false;
        n++;
        if (*p == ',') { p++; continue; }
        if (*p == ']') { p++; break; }
        return false;
      }
    }
    if (!EQ8(p, "},\"ie\":")) return false;
    SKIP("},\"ie\":");
    if (!fast_num(p, ie)) return false;
    END_ROW();
    ref(0, a);
    for (u32 i = 0; i < n; i++) ref(1, us[i]);
    put_const(ie, a, us, n);
    pp = p;
    return true;
  }
  if (EQ8(p, "{\"bvar\":")) {
    p += 8;
    if (!fast_num(p, a)) return false;
    if (!EQ8(p, ",\"ie\":")) return false;
    SKIP(",\"ie\":");
    if (!fast_num(p, ie)) return false;
    END_ROW();
    put(ie, T_BVAR, a, 0, 0);
    pp = p;
    return true;
  }
  if (EQ16(p, "{\"forallE\":{")) {
    SKIP("{\"forallE\":{");
    u32 bi;
    if (!EQ16(p, "\"binderInfo\":")) return false;
    SKIP("\"binderInfo\":");
    if (!fast_binfo(p, bi)) return false;
    if (!EQ8(p, "\"body\":")) return false;
    SKIP("\"body\":");
    if (!fast_num(p, b)) return false;
    if (!EQ8(p, ",\"name\":")) return false;
    SKIP(",\"name\":");
    if (!fast_num(p, c)) return false;
    if (!EQ8(p, ",\"type\":")) return false;
    SKIP(",\"type\":");
    if (!fast_num(p, a)) return false;
    if (!EQ8(p, "},\"ie\":")) return false;
    SKIP("},\"ie\":");
    if (!fast_num(p, ie)) return false;
    END_ROW();
    ref(2, a);
    ref(2, b);
    ref(0, c);
    put(ie, T_PI, row_at(a), row_at(b), c | (bi << 30));
    pp = p;
    return true;
  }
  if (EQ8(p, "{\"in\":")) {
    SKIP("{\"in\":");
    u32 in;
    if (!fast_num(p, in)) return false;
    if (EQ16(p, ",\"num\":{\"i\":")) {
      SKIP(",\"num\":{\"i\":");
      const u8* s = p;
      while ((u32)*p - '0' <= 9) p++;
      const size_t n = (size_t)(p - s);
      if (n == 0 || (n > 1 && *s == '0')) return false;
      if (!EQ8(p, ",\"pre\":")) return false;
      SKIP(",\"pre\":");
      if (!fast_num(p, a)) return false;
      END_ROW2();
      put_name_num(in, a, s, n);
      pp = p;
      return true;
    }
    if (!EQ16(p, ",\"str\":{\"pre\":")) return false;
    SKIP(",\"str\":{\"pre\":");
    if (!fast_num(p, a)) return false;
    if (!EQ8(p, ",\"str\":\"")) return false;
    SKIP(",\"str\":\"");
    const u8* s = p;
    for (;;) {
      u8 ch = *p;
      if (ch == '"') break;
      if (ch < 32 || ch == '\\' || ch >= 0x80) return false;
      p++;
    }
    size_t n = (size_t)(p - s);
    p++;
    END_ROW2();
    put_name(in, a, keep_str(s, n)->s, n);
    pp = p;
    return true;
  }
  return false;
#undef END_ROW
#undef END_ROW2
}

// A list of numbers goes to the end of `list`, how many there are to n.
FORCE_INLINE bool Worker::fast_ids(const u8*& p, u32& n) {
  n = 0;
  if (*p++ != '[') return false;
  if (*p == ']') { p++; return true; }
  for (;;) {
    u32 x;
    if (!fast_num(p, x)) return false;
    list.push(x);
    n++;
    const u8 c = *p++;
    if (c == ']') return true;
    if (c != ',') return false;
  }
}
// The same as fast_line for theorems and definitions.
NOINLINE bool Worker::fast_decl(const u8*& pp) {
  const u8* p = pp;
  const bool def = EQ8(p, "{\"def\":{");
  if (!def && !EQ8(p, "{\"thm\":{")) return false;
  SKIP("{\"thm\":{");
  D x;
  list.clear();
  if (!EQ8(p, "\"all\":")) return false;
  SKIP("\"all\":");
  if (!fast_ids(p, x.all_n)) return false;
  if (def) {
    if (!EQ8(p, ",\"hints\":")) return false;
    SKIP(",\"hints\":");
    if (EQ8(p, "\"abbrev\"")) { SKIP("\"abbrev\""); x.d.hint = HINT_ABBREV; }
    else if (EQ8(p, "\"opaque\"")) { SKIP("\"opaque\""); x.d.hint = HINT_OPAQUE; }
    else if (EQ16(p, "{\"regular\":")) {
      SKIP("{\"regular\":");
      x.d.hint = HINT_REGULAR;
      if (!fast_num(p, x.d.height) || *p++ != '}') return false;
    } else return false;
  }
  if (!EQ16(p, ",\"levelParams\":")) return false;
  SKIP(",\"levelParams\":");
  x.lps_at = list.n;
  if (!fast_ids(p, x.lps_n)) return false;
  if (!EQ8(p, ",\"name\":")) return false;
  SKIP(",\"name\":");
  if (!fast_num(p, x.d.name)) return false;
  if (def) {
    if (EQ24(p, ",\"safety\":\"safe\"")) { SKIP(",\"safety\":\"safe\""); x.d.safety = SAFE; }
    else if (EQ24(p, ",\"safety\":\"unsafe\"")) { SKIP(",\"safety\":\"unsafe\""); x.d.safety = UNSAFE; }
    else if (EQ24(p, ",\"safety\":\"partial\"")) { SKIP(",\"safety\":\"partial\""); x.d.safety = PARTIAL; }
    else return false;
  }
  if (!EQ8(p, ",\"type\":")) return false;
  SKIP(",\"type\":");
  if (!fast_num(p, x.d.type)) return false;
  if (!EQ16(p, ",\"value\":")) return false;
  SKIP(",\"value\":");
  if (!fast_num(p, x.d.value)) return false;
  if (!EQ8(p, "}}\n")) return false;
  pp = p + 3;
  ref(0, x.d.name);
  ref(2, x.d.type);
  ref(2, x.d.value);
  x.d.type = row_at(x.d.type);
  x.d.value = row_at(x.d.value);
  for (u32 i = 0; i < list.n; i++) ref(0, list[i]);
  x.d.kind = def ? DK_DEF : DK_THM;
  finish_lps(x);
  x.d.ext = keep_list(list.d, x.all_n);
  emit_single(x.d);
  return true;
}

// Where a line ends shows only when it has been read, so that none can be begun
// before the text of the one before it is there. The disk brings the text to the
// main memory, which is far away: so it is asked for some thirty lines ahead.
static const u32 TEXT_AHEAD = 2048;

#if VEC_LAYOUT
// Reads applications from q on as long as they are written as above, at most
// `most` lines, which start before limit. Returns how many; q is after them.
u32 Worker::app_lines(const u8*& q, const u8* limit, u32 most) {
  static const u32 START = 14;     // {"app":{"arg":
  static const u32 LONGEST = 64;   // no such line is longer
  if (!EQ16(q, "{\"app\":{\"arg\":") || !ck->known[2]) return 0;
  const u32 start = ck->next[2], room = claimed < Between::ID_MAX ? claimed : Between::ID_MAX;
  if (start >= room) return 0;
  if ((size_t)(limit - q) < most * LONGEST) most = 1;
  const u32 stop = most < room - start ? start + most : room;
  between.go_to(start);
  const Rows nodes = G.nodes;
  Row* r = &nodes[row_at(start)];   // all 0 until now
  const u8* x = q + START;
  vec::Text now = between.text;
  u32 id = start, left = between.left;
  for (;;) {
    const vec::Text line = vec::text(x);
    __builtin_prefetch(x + TEXT_AHEAD);
    const u32 signs = vec::after_digits(line);
    const u32 f = vec::first(signs), n = vec::first((u32)((u64)signs >> f >> 4));
    const vec::Layout& how = vec::APP.v[f * 16 + n];
    const u8* const y = x + f + n + 4;   // the end of the second number
    const vec::Text wrong = vec::wrong(line, how), tail = vec::text(y);
    // Nearly always the next line is one of these as well.
    const u32 off = vec::top_bits(vec::either(wrong, vec::differ(now, tail, between.whole)));
    if (UNLIKELY(off) && (vec::top_bits(wrong) || (~vec::same(now, tail) & between.end))) break;
    u32 a, b;
    vec::numbers(line, x + f + 4, how, &b, &a);
    if (UNLIKELY(a >= id || b >= id)) break;
    a = row_at(a);
    b = row_at(b);
    DCHECK(!get_field(r->w) && !get_field(r->a) && !get_field(r->b));
    put_field(r->a, a);
    put_field(r->b, b);
    put_field(r->w, (u32)T_APP);
    nodes.fetch(a);
    nodes.fetch(b);
    r++;
    x = y + between.len + START;
    if (UNLIKELY(!left)) {
      between.id = id;
      between.carry();
      now = between.text;
      left = 10;
    } else {
      now = vec::add(now, between.one);
    }
    left--;
    if (++id == stop || UNLIKELY(off)) break;
  }
  between.id = id;
  between.left = left;
  between.text = now;
  ck->next[2] = id;
  q = x - START;
  return id - start;
}

// The same for one line with a binder, which is written as
//   {"ie":ID,"lam":{"binderInfo":"K","body":B,"name":N,"type":A}}
//   {"forallE":{"binderInfo":"K","body":B,"name":N,"type":A},"ie":ID}
FORCE_INLINE bool Worker::binder_line(const u8*& q) {
  const u64 head = load64(q);
  const bool lam = (head & 0xFFFFFFFFFFFFull) == lit_val_now<'{', '"', 'i', 'e', '"', ':'>;
  if (!lam && head != lit_val_now<'{', '"', 'f', 'o', 'r', 'a', 'l', 'l'>) return false;
  const u32 id = ck->next[2];
  if (!ck->known[2] || id >= claimed || id >= Between::ID_MAX) return false;
  between.go_to(id);
  const u8* x;
  if (lam) {
    // The text between two applications has the number too, after two bytes more.
    const u32 need = between.end >> 2 & ~3u;
    if (~vec::same(vec::text(q - 1), between.text) & need) return false;
    x = q + between.len - 3;
    if (load64(x) != lit_val_now<',', '"', 'l', 'a', 'm', '"', ':', '{'>) return false;
    x += 8;
  } else {
    if (load32(q + 8) != (u32)lit_val_now<'E', '"', ':', '{'>) return false;
    x = q + 12;
  }
  const vec::BinderInfo& info = vec::BINDER_INFO.v[x[15] & 15];
  if ((~vec::same(vec::text(x), vec::text(info.text)) & info.need) | ((load64(x + 32) & info.mask) ^ info.rest)) return false;
  x += info.len;
  const vec::Text line = vec::text(x);
  const u32 signs = vec::after_digits(line);
  const u32 f = vec::first(signs), n = vec::first((u32)((u64)signs >> f >> 6));
  const vec::Layout& how = vec::BINDER.v[f * 16 + n];
  const u8* const z = x + f + n + 12;   // the third number
  const vec::Text last = vec::text(z);
  const u32 m = vec::first(vec::after_digits(last));
  const vec::Layout& how3 = vec::SINGLE.v[m];
  if (vec::top_bits(vec::either(vec::wrong(line, how), vec::wrong(last, how3)))) return false;
  const u8* const y = z + m;
  if (lam) {
    if ((load32(y) & 0xFFFFFF) != (u32)lit_val_now<'}', '}', '\n'>) return false;
  } else {
    if (~vec::same(vec::text(y), between.text) & between.end) return false;
  }
  u32 b, name;
  vec::numbers(line, x + f + 6, how, &b, &name);
  u32 a = vec::number(last, how3);
  if (UNLIKELY(a >= id || b >= id || name >= ck->next[0])) return false;
  a = row_at(a);
  b = row_at(b);
  const Rows nodes = G.nodes;
  Row& r = nodes[row_at(id)];
  DCHECK(!get_field(r.w) && !get_field(r.a) && !get_field(r.b));
  put_field(r.a, a);
  put_field(r.b, b);
  put_field(r.c, name | (u32)info.info << 30);
  put_field(r.w, (u32)(lam ? T_LAM : T_PI));
  nodes.fetch(a);
  nodes.fetch(b);
  ck->next[2] = id + 1;
  q = y + (lam ? 3 : between.len);
  return true;
}
#elif VEC_TEXT
// Reads applications from q on as long as they are written as above, at most
// `most` lines, which start before limit. Returns how many; q is after them.
u32 Worker::app_lines(const u8*& q, const u8* limit, u32 most) {
  static const u32 START = 14;   // {"app":{"arg":
  if (!EQ16(q, "{\"app\":{\"arg\":") || !ck->known[2]) return 0;
  const u32 first = ck->next[2], room = claimed < Between::ID_MAX ? claimed : Between::ID_MAX;
  if (first >= room) return 0;
  const u32 stop = most < room - first ? first + most : room;
  between.go_to(first);
  Between t = between;
  const u8* p = q;
  for (;;) {
    const u8* x = p + START;
    __builtin_prefetch(x + TEXT_AHEAD);
    const u64 d = vec::digits(vec::text(x));
    const u32 m = (u32)__builtin_ctzll(~d);
    const u8* y = x + m + 6;
    const u32 n = (u32)__builtin_ctzll(~(d >> (m + 6)));
    // One to nine digits each. What begins with a 0 is left to others.
    if (UNLIKELY(m - 1 > 8 || n - 1 > 8 || *x == '0' || *y == '0')) break;
    constexpr u64 FN = lit_val(",\"fn\":", 6, 0) << 16;   // FTLC would work it out each time
    if (UNLIKELY(load64(x + m) << 16 != FN)) break;
    y += n;
    const u32 same = vec::same(vec::text(y), t.text);
    if (UNLIKELY((same & t.end) != t.end)) break;
    u32 a, b;
    vec::two_numbers(x + m, m, y, n, &b, &a);
    if (UNLIKELY(a >= t.id || b >= t.id)) break;
    a = row_at(a);
    b = row_at(b);
    Row& r = G.nodes[row_at(t.id)];   // all 0 until now
    DCHECK(!get_field(r.w) && !get_field(r.a) && !get_field(r.b));
    put_field(r.a, a);
    put_field(r.b, b);
    put_field(r.w, (u32)T_APP);
    G.nodes.fetch(a);
    G.nodes.fetch(b);
    p = y + t.len;
    t.next();
    if ((same & t.all) != t.all || t.id == stop || p >= limit) break;
  }
  between = t;
  ck->next[2] = t.id;
  q = p;
  return t.id - first;
}
#endif

void Worker::parse(const u8* begin, const u8* limit, bool first_chunk) {
  // Lines that start in [begin, limit) are ours. The data extends to
  // data_end, which is past the end of the last such line.
  const u8* q = begin;
  u64 lines = 0;
  if (first_chunk && q < limit) {
    // the header
    const u8* nl = (const u8*)memchr(q, '\n', (size_t)(data_end - q));
    const u8* end = nl ? nl : data_end;
    if (!general_line(q, end)) bad();
    q = nl ? nl + 1 : data_end;
    lines++;
  }
  while (q < limit) {
    if (UNLIKELY(claimed - ck->next[2] < BATCH) && claimed < others_from) claim(ck->next[2]);
    for (u32 k = 0; k < BATCH && q < limit; k++) {
      __builtin_prefetch(q + TEXT_AHEAD);
      __builtin_prefetch(q + TEXT_AHEAD + 64);
#if VEC_TEXT
      if (LIKELY(!g_general_only)) {
        if (const u32 n = app_lines(q, limit, BATCH - k)) {
          lines += n;
          k += n - 1;
          continue;
        }
#if VEC_LAYOUT
        if (binder_line(q)) {
          lines++;
          continue;
        }
#endif
      }
#endif
      lines++;
      if (LIKELY(!g_general_only) && (LIKELY(fast_line(q)) || fast_decl(q))) continue;
      const u8* nl = (const u8*)memchr(q, '\n', (size_t)(data_end - q));
      const u8* end = nl ? nl : data_end;
      if (general_line(q, end)) bad();   // a header after the first line
      q = nl ? nl + 1 : data_end;
    }
    finish_rows();
  }
  ck->lines += lines;
}

// ---------------------------------------------------------------------------
// The header: which format is this?

// Returns 31, 32, or 0 for a format this checker does not know (decline).
// Throws ParseError if the line is not a well-formed header.
// For a first line that is not well formed, or not a header: Lean 4.37 does not
// read it, so the format is taken from the text that every exporter writes.
bool looks_like_31(const u8* b, const u8* end) {
  static const char text[] = "\"format\":{\"version\":\"3.1";
  const size_t n = sizeof text - 1;
  for (; (size_t)(end - b) >= n; b++)
    if (*b == '"' && memcmp(b, text, n) == 0) return true;
  return false;
}

int header_format(Worker& w, const u8* b, const u8* end) {
  // Validate the line as a whole first.
  Chunk scratch;
  scratch.known[0] = scratch.known[1] = scratch.known[2] = true;
  w.ck = &scratch;
  if (!w.general_line(b, end)) bad();
  // Now find meta.format.version. The line is known to be well formed.
  w.p = b;
  w.e = end;
  w.ws();
  w.expect('{');
  int found = 0;
  int fmt = 32;
  Vec<u8> ver;
  w.members([&](Key k) {
    if (k != kMeta) bad();
    w.expect('{');
    // members of meta: arbitrary keys
    w.ws();
    if (w.at() == '}') { w.p++; return; }
    for (;;) {
      const u8* s;
      size_t n;
      w.string(&s, &n);
      bool is_format = n == 6 && memcmp(s, "format", 6) == 0;
      w.ws();
      w.expect(':');
      w.ws();
      if (is_format && w.at() == '{') {
        w.p++;
        w.ws();
        if (w.at() == '}') {
          w.p++;
        } else {
          for (;;) {
            w.string(&s, &n);
            bool is_version = n == 7 && memcmp(s, "version", 7) == 0;
            w.ws();
            w.expect(':');
            w.ws();
            if (is_version && w.at() == '"') {
              w.string(&s, &n);
              ver.clear();
              ver.append(s, n);
              found++;
            } else {
              if (is_version) found += 2;   // a version that is not a string
              w.skip_value();
            }
            w.ws();
            if (w.at() == ',') { w.p++; w.ws(); continue; }
            if (w.at() == '}') { w.p++; break; }
            bad();
          }
        }
      } else {
        if (is_format) found += 2;
        w.skip_value();
      }
      w.ws();
      if (w.at() == ',') { w.p++; w.ws(); continue; }
      if (w.at() == '}') { w.p++; break; }
      bad();
    }
  });
  if (found == 0) return 32;   // Lean's reader does not look at the header
  if (found != 1) return 0;
  // major.minor
  size_t i = 0;
  u64 major = 0, minor = 0;
  if (ver.n == 0 || ver[0] < '0' || ver[0] > '9') return 0;
  while (i < ver.n && ver[i] >= '0' && ver[i] <= '9' && major < 1000) major = major * 10 + (ver[i++] - '0');
  if (i >= ver.n || ver[i] != '.') return 0;
  i++;
  if (i >= ver.n || ver[i] < '0' || ver[i] > '9') return 0;
  while (i < ver.n && ver[i] >= '0' && ver[i] <= '9' && minor < 1000) minor = minor * 10 + (ver[i++] - '0');
  if (major != 3) return 0;
  if (minor <= 1) fmt = 31;
  else if (minor == 2) fmt = 32;
  else return 0;
  return fmt;
}

// ---------------------------------------------------------------------------
// Name index.

// Insert name id, which has the hash h, into the index when all names are there.
// Returns the id already there with the same content, or NONE.
u32 name_index_insert(u32 id, u64 h) {
  const NameEnt& en = G.names[id];
  for (u32 i = (u32)h;; i++) {
    u64* const place = &G.name_index[i & G.name_index_mask];
    u64 x = __atomic_load_n(place, __ATOMIC_ACQUIRE);
    if (!x && __atomic_compare_exchange_n(place, &x, name_mark(h, id), false, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) return NONE;
    if (x >> 32 == h >> 32 && name_ent_eq(G.names[(u32)x - 1], en)) return (u32)x - 1;
  }
}
u32 name_index_insert(u32 id) { return name_index_insert(id, name_ent_hash(G.names[id])); }

// An index with room for n names and more, all of it free.
void make_name_index(u64 n) {
  const u64 want = (n + 128) / 3 * 4 + 16;   // the well-known names may come on top
  u64 cap = 64;
  while (cap < want) cap <<= 1;
  G.name_index = (u64*)reserve_pages((size_t)cap * 8);
  G.name_index_mask = (u32)(cap - 1);
}

// The well-known names have an id each: the one in the file, or if they are not
// there the one that is kept for them, from `base` on.
const u32 WK_ROOM = WKI_COUNT + 1;
void name_wellknown(u32 base, bool all_read) {
  static const char* const names[WK_ROOM] = {
#define X(id, str) str,
      WK_NAMES(X)
#undef X
      "Decidable"};   // the one prefix that is not well known itself
  u32 id[WK_ROOM];
  // First those of one component: the others have one of them before the dot.
  for (const bool two : {false, true}) {
    for (u32 i = 0; i < WK_ROOM; i++) {
      const char* s = names[i];
      const char* const dot = strchr(s, '.');
      if ((dot != nullptr) != two) continue;
      u32 pre = 0;
      if (two) {
        u32 k = 0;
        while (strlen(names[k]) != (size_t)(dot - s) || memcmp(names[k], s, (size_t)(dot - s)) != 0) k++;
        pre = id[k];
        s = dot + 1;
      }
      const u32 len = (u32)strlen(s);
      NameEnt& e = G.names[base + i];
      e = G.names[0];
      id[i] = find_name_str(pre, (const u8*)s, len);
      if (id[i] != NONE) continue;
      id[i] = base + i;
      e.pre = pre;
      e.len_kind = len | (NK_STR << 30);
      e.str = (const u8*)s;
      if (all_read) name_index_insert(base + i);
    }
  }
  u32 i = 0;
#define X(wk, str) WK.wk = id[i++];
  WK_NAMES(X)
#undef X
}

// Give every well-known name an id. All names are there.
void add_wellknown_names() {
  if ((u64)G.nnames + WK_ROOM > G.name_cap) decline("name table full");
  G.nnames += WK_ROOM;
  name_wellknown(G.nnames - WK_ROOM, true);
}

template <class F> void run_parallel(int threads, F&& f) {
  if (threads <= 1) {
    f(0);
    return;
  }
  std::vector<std::thread> ts;
  for (int t = 1; t < threads; t++) ts.emplace_back([&f, t] { f(t); });
  f(0);
  for (auto& t : ts) t.join();
}

}  // namespace

// While the file is read, only the names of chunks that are fitted count.
static bool name_stands(u32 id) { return !g_meanwhile || id < g_fitted[0].load(std::memory_order_acquire); }

u32 find_name_str(u32 pre, const u8* s, size_t len) {
  if (!G.name_index) return NONE;
  const u64 h = name_key_hash(pre, NK_STR, s, len, 0);
  for (u32 i = (u32)h;; i++) {
    const u64 x = __atomic_load_n(&G.name_index[i & G.name_index_mask], __ATOMIC_ACQUIRE);
    if (!x) return NONE;
    if (x >> 32 != h >> 32 || !name_stands((u32)x - 1)) continue;
    const NameEnt& en = G.names[(u32)x - 1];
    if (en.pre == pre && en.len_kind == ((u32)len | (NK_STR << 30)) && memcmp(en.str, s, len) == 0) return (u32)x - 1;
  }
}

u32 find_name_num(u32 pre, u64 v) {
  if (!G.name_index) return NONE;
  const u64 h = name_key_hash(pre, NK_NUM, nullptr, 0, v);
  for (u32 i = (u32)h;; i++) {
    const u64 x = __atomic_load_n(&G.name_index[i & G.name_index_mask], __ATOMIC_ACQUIRE);
    if (!x) return NONE;
    if (x >> 32 != h >> 32 || !name_stands((u32)x - 1)) continue;
    const NameEnt& en = G.names[(u32)x - 1];
    if (en.pre == pre && en.len_kind == (NK_NUM << 30) && en.num == v) return (u32)x - 1;
  }
}

// While the file is read: beyond all names that it can have.
void find_wellknown_names() { name_wellknown(G.name_cap - WK_ROOM, false); }

u32 export_let_name(u32 gid) {
  // Nobody can say before the whole file is read. Then the record has its turn.
  if (g_meanwhile) decline("the name of a let is not known yet");
  gid = row_number(gid);
  u32 lo = 0, hi = G.nlets;
  while (lo < hi) {
    u32 mid = lo + (hi - lo) / 2;
    u32 id = (u32)(G.lets[mid] >> 32);
    if (id == gid) return (u32)G.lets[mid];
    if (id < gid) lo = mid + 1;
    else hi = mid;
  }
  return 0;
}

u32 find_name_path(const char* dotted) {
  u32 cur = 0;
  const char* s = dotted;
  while (*s) {
    const char* dot = strchr(s, '.');
    size_t n = dot ? (size_t)(dot - s) : strlen(s);
    const u32 pre = cur;
    cur = find_name_str(pre, (const u8*)s, n);
    if (cur == NONE && n && strspn(s, "0123456789") == n) cur = find_name_num(pre, strtoull(s, nullptr, 10));
    if (cur == NONE) return NONE;
    s += n;
    if (*s == '.') s++;
  }
  return cur;
}

bool name_eq_content(u32 a, u32 b) {
  while (a != b) {
    if (a == 0 || b == 0) return false;
    const NameEnt& x = G.names[a];
    const NameEnt& y = G.names[b];
    if (x.len_kind != y.len_kind) return false;
    if (name_kind(x) == NK_NUM) {
      if (x.num != y.num) return false;
    } else if (memcmp(x.str, y.str, name_len(x)) != 0) {
      return false;
    }
    a = x.pre;
    b = y.pre;
  }
  return true;
}

char* name_to_string(u32 id) {
  Vec<u32> parts;
  for (u32 c = id; c != 0 && c < G.nnames; c = G.names[c].pre) parts.push(c);
  Vec<char> out;
  if (parts.n == 0) {
    const char* anon = "[anonymous]";
    out.append(anon, strlen(anon));
  }
  for (u32 i = parts.n; i-- > 0;) {
    const NameEnt& en = G.names[parts[i]];
    if (out.n) out.push('.');
    if (name_kind(en) == NK_NUM) {
      char tmp[32];
      int k = snprintf(tmp, sizeof tmp, "%llu", (unsigned long long)en.num);
      out.append(tmp, (size_t)k);
    } else {
      out.append((const char*)en.str, name_len(en));
    }
  }
  out.push(0);
  char* r = out.d;
  out.d = nullptr;
  out.n = out.cap = 0;
  return r;
}

// ---------------------------------------------------------------------------
// Attributes that had to wait for another chunk.

namespace {

// Settle one row, its parts first. Several threads may settle the same row at
// once: see finish_late.
void settle_row(u32 root, Vec<u32>& stack) {
  stack.clear();
  stack.push(root);
  while (stack.n) {
    u32 id = stack.back();
    const Row& n = G.nodes[id];
    u32 w = row_word(id);
    if (finish_late(id)) {
      stack.n--;
      continue;
    }
    auto part = [&](u32 k) {
      if (!(row_word(k) & F_READY)) stack.push(k);
    };
    switch (node_tag(w)) {
      case T_APP: case T_LAM: case T_PI: part(n.a); part(n.b); break;
      case T_LET: part(n.a); part(n.b); part(n.c); break;
      case T_PROJ: part(n.c); break;
      case T_MDATA: part(n.a); break;
      default: bug(__FILE__, __LINE__, "a row whose attributes cannot be settled");
    }
  }
}

}  // namespace

// ---------------------------------------------------------------------------
// Reading.

namespace {

static const size_t CHUNK = getenv("PLU_CHUNK") ? strtoull(getenv("PLU_CHUNK"), nullptr, 10) : (size_t)2 << 20;
// How many rows a thread claims at a time (see Worker::claim): a small part of
// what a chunk has, also of the tiny ones that tests are made of.
static u32 claim_step() {
#ifdef PLU_DEBUG
  static const char* const n = getenv("PLU_CLAIM");   // testing
  if (n) return (u32)atoi(n);
#endif
  return CHUNK >= (size_t)2 << 20 ? 256 : CHUNK >= 16384 ? (u32)(CHUNK / 8192) : 1;
}
// The text comes in pieces small enough to stay in the processor's own cache
// together with the rows that are made of them.
static const size_t PIECE = getenv("PLU_PIECE") ? strtoull(getenv("PLU_PIECE"), nullptr, 10) : (size_t)128 << 10;
const size_t FRONT = 64;   // bytes that may be looked at before the text

// The table of copies is of no use any more when all rows are finished, but its
// pages are there. What is made next goes there as far as it fits. It is not
// cleared.
struct Spare {
  u8 *at, *end;
  Spare(u8* p, size_t bytes) : at(p), end(p + bytes) {}
  // What is unused, from where a large page begins.
  Range rest() const {
    const uintptr_t LARGE = (uintptr_t)2 << 20, from = ((uintptr_t)at + LARGE - 1) & ~(LARGE - 1);
    return from < (uintptr_t)end ? Range{(void*)from, (uintptr_t)end - from} : Range{};
  }
  void* take(size_t bytes) {
    bytes = (bytes + 63) & ~(size_t)63;
#ifndef PLU_DEBUG   // reserve_pages sees to it that nobody writes past the end
    if (bytes <= (size_t)(end - at)) {
      u8* const p = at;
      at += bytes;
      return p;
    }
#endif
    return reserve_pages(bytes);
  }
};

// ---------------------------------------------------------------------------
// An export that is not in memory.
//
// A disk that is asked for little at a time does a fraction of what it could,
// and who asked can do nothing but wait. So threads that do nothing else ask for
// the chunks ahead, many at the same time. They have them put where they are to
// be parsed, and not into the system's memory first: nobody needs them twice.
struct Feed {
  static const u32 MOST = 256;
  static const u64 NOT_YET = ~0ull, END = ~0ull - 1;
  // What comes with a chunk from before and after it. (Reading past the
  // system's memory goes by whole blocks of the disk.)
  static const size_t EDGE = 4096;
  struct alignas(64) Slot {
    u8* text = nullptr;
    u64 from = 0;                     // where in the file it starts
    size_t have = 0;
    std::atomic<u64> holds{NOT_YET};  // the chunk that is here to be parsed
    u64 next = 0;                     // the chunk that may come here now
    pthread_cond_t vacant = PTHREAD_COND_INITIALIZER;
  };

  int fd = -1, direct = -1;
  char* map = nullptr;              // only to ask what of the file is in the system's memory
  u64 size = 0, nchunks = 0;
  u32 nthreads = 16, nslots = 48;
  Slot* slots = nullptr;
  std::atomic<u64> next_read{0}, next_take{0};
  pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
  pthread_cond_t news = PTHREAD_COND_INITIALIZER;
  Range mem = {};                   // where the slots' texts are
  u32 waiting = 0;
  double waited = 0, no_room = 0;   // seconds, all threads together
  std::atomic<u64> nhere{0};
  double last_at = 0;               // when the last of them came
  bool stopped = false;
  std::vector<pthread_t> threads;

  Slot& slot(u64 chunk) { return slots[chunk % nslots]; }

  void open(const char* path, int fd_, u64 size_) {
    fd = fd_;
    size = size_;
    nchunks = (size + CHUNK - 1) / CHUNK;
    if (const char* s = getenv("PLU_FEED")) {   // tuning: THREADS,SLOTS
      unsigned x, y;
      if (sscanf(s, "%u,%u", &x, &y) == 2 && x && x <= y && y <= MOST) nthreads = x, nslots = y;
    }
    if (nslots > nchunks) nslots = (u32)nchunks;
    if (nthreads > nslots) nthreads = nslots;
#ifdef O_DIRECT
    if (CHUNK % EDGE == 0) direct = ::open(path, O_RDONLY | O_DIRECT);
#else
    (void)path;
#endif
    // One block more before each text, which may be looked at, and one after.
    const size_t each = (CHUNK + EDGE - 1) / EDGE * EDGE + 4 * EDGE;
    mem.bytes = each * nslots + EDGE;
    mem.p = reserve_pages(mem.bytes);
    u8* const first = (u8*)(((uintptr_t)mem.p + EDGE - 1) & ~(uintptr_t)(EDGE - 1));
    slots = new Slot[nslots];
    for (u32 i = 0; i < nslots; i++) {
      slots[i].text = first + each * i + EDGE;
      slots[i].next = i;
    }
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, (size_t)256 << 10);
    for (u32 i = 0; i < nthreads; i++) {
      pthread_t th;
      if (pthread_create(&th, &attr, [](void* p) -> void* { ((Feed*)p)->read_ahead(); return nullptr; }, this) != 0) break;
      threads.push_back(th);
    }
    if (threads.empty()) decline("cannot start a thread");
  }

#ifdef __linux__
  // Some of the file is in the system's memory.
  void partly_there(int file, u64 bytes) {
    if (sysconf(_SC_PAGESIZE) != (long)EDGE) return;
    void* const m = mmap(nullptr, (size_t)bytes, PROT_READ, MAP_SHARED, file, 0);
    if (m != MAP_FAILED) map = (char*)m;
  }
  // How much is, from here on?
  size_t in_memory(u64 from, size_t want) const {
    unsigned char in[256];
    size_t n = 0;
    while (n < want) {
      const size_t step = want - n < EDGE * sizeof in ? want - n : EDGE * sizeof in, pages = (step + EDGE - 1) / EDGE;
      if (mincore(map + from + n, step, in) != 0) break;
      size_t k = 0;
      while (k < pages && (in[k] & 1)) k++;
      n += k * EDGE;
      if (k < pages) break;
    }
    return n < want ? n : want;
  }
#endif

  void read(u64 chunk, Slot& s) {
    const u64 lo = chunk * CHUNK, from = lo > EDGE ? lo - EDGE : 0;
    const u64 to = lo + CHUNK + EDGE < size ? lo + CHUNK + EDGE : size;
    const size_t want = (size_t)(to - from);
    size_t got = 0;
#ifdef __linux__
    if (map && direct >= 0) {
      // What is in memory comes from there, and makes room for what follows. The
      // chunks before and after it need its ends too.
      const size_t there = in_memory(from, want);
      while (got < there) {
        const ssize_t r = pread(fd, s.text + got, there - got, (off_t)(from + got));
        if (r <= 0) break;
        got += (size_t)r;
      }
      if (got < want) got &= ~(EDGE - 1);
      if (got > 4 * EDGE) posix_fadvise(fd, (off_t)(from + 2 * EDGE), (off_t)(got - 4 * EDGE), POSIX_FADV_DONTNEED);
    }
#endif
    while (got < want) {
      ssize_t r = -1;
      if (direct >= 0 && got % EDGE == 0)
        r = pread(direct, s.text + got, (want - got + EDGE - 1) & ~(EDGE - 1), (off_t)(from + got));
      if (r < 0) {
#ifdef __linux__
        // Through the system's memory after all. It would ask for one piece
        // after the other; this makes it ask for all of them.
        const size_t STEP = (size_t)128 << 10;
        for (size_t at = got; at < want; at += STEP) posix_fadvise(fd, (off_t)(from + at), (off_t)STEP, POSIX_FADV_WILLNEED);
#endif
        r = pread(fd, s.text + got, want - got, (off_t)(from + got));
      }
      if (r < 0) decline("cannot read the export");
      if (r == 0) break;
      got += (size_t)r;
    }
    s.from = from;
    s.have = got < want ? got : want;
    memset(s.text + s.have, 0, PAD);
  }

  void read_ahead() {
    for (;;) {
      const u64 chunk = next_read.fetch_add(1);
      if (chunk >= nchunks) return;
      Slot& s = slot(chunk);
      pthread_mutex_lock(&mutex);
      if (s.next != chunk && !stopped) {
        const double t0 = now_seconds();
        while (s.next != chunk && !stopped) pthread_cond_wait(&s.vacant, &mutex);
        no_room += now_seconds() - t0;
      }
      const bool stop = stopped;
      pthread_mutex_unlock(&mutex);
      if (stop) return;
      read(chunk, s);
      if (nhere.fetch_add(1) + 1 == nchunks) last_at = now_seconds();
      s.holds.store(chunk, std::memory_order_release);
      wake();
    }
  }

  // The next chunk to parse, if it is here.
  u64 take() {
    u64 chunk = next_take.load(std::memory_order_relaxed);
    for (;;) {
      if (chunk >= nchunks) return END;
      if (slot(chunk).holds.load(std::memory_order_acquire) != chunk) return NOT_YET;
      if (next_take.compare_exchange_weak(chunk, chunk + 1)) return chunk;
    }
  }
  // Are so many chunks here that nobody has taken, or all that are left? It is
  // enough to look at the last of them: they come in about in order.
  bool many_here(u64 many) {
    u64 chunk = next_take.load(std::memory_order_relaxed);
    if (chunk >= nchunks) return false;
    chunk = chunk + many - 1 < nchunks ? chunk + many - 1 : nchunks - 1;
    return slot(chunk).holds.load(std::memory_order_acquire) == chunk;
  }
  void give_back(u64 chunk) {
    Slot& s = slot(chunk);
    pthread_mutex_lock(&mutex);
    s.next = chunk + nslots;
    pthread_cond_broadcast(&s.vacant);
    pthread_mutex_unlock(&mutex);
  }

  // Wait until something may have changed.
  void wait() {
    const double t0 = now_seconds();
    struct timespec to;
    clock_gettime(CLOCK_REALTIME, &to);
    to.tv_nsec += 1000000;
    if (to.tv_nsec >= 1000000000) to.tv_nsec -= 1000000000, to.tv_sec++;
    pthread_mutex_lock(&mutex);
    const u64 chunk = next_take.load();
    if (chunk >= nchunks || slot(chunk).holds.load() != chunk) {
      waiting++;
      pthread_cond_timedwait(&news, &mutex, &to);
      waiting--;
    }
    waited += now_seconds() - t0;
    pthread_mutex_unlock(&mutex);
  }
  void wake() {
    pthread_mutex_lock(&mutex);
    if (waiting) pthread_cond_broadcast(&news);
    pthread_mutex_unlock(&mutex);
  }

  void close() {
    if (threads.empty()) return;
    pthread_mutex_lock(&mutex);
    stopped = true;
    for (u32 i = 0; i < nslots; i++) pthread_cond_broadcast(&slots[i].vacant);
    pthread_mutex_unlock(&mutex);
    for (pthread_t th : threads) pthread_join(th, nullptr);
    if (direct >= 0) ::close(direct);
  }
};

struct Reader {
  int fd = -1;
  u64 size = 0;
  u64 nchunks = 0;
  Chunk* chunks = nullptr;
  std::atomic<u64> next_chunk{0};
  std::atomic<bool> failed{false};
  std::vector<Worker*> workers;

  // The chunks are fitted together in order, as soon as all before are parsed:
  // from then on it is certain that what they mention is there. Then the rows
  // that had to wait for another chunk are finished, soon, since every row made
  // of one that waits has to wait as well.
  enum : u8 { PARSED = 1, SETTLED = 2 };
  std::atomic<u8>* parsed = nullptr;
  // Has the chunk that is next by this count got that far? Others may raise the
  // count at any time, so it is read once.
  bool is_next(const std::atomic<u64>& count, u8 state) const {
    const u64 i = count.load();
    return i < nchunks && parsed[i].load() >= state;
  }
  std::atomic<u64> nfit{0};           // chunks fitted
  std::atomic<u64> next_settle{0};    // the next chunk whose late rows nobody has taken
  InOrder fitting;
  u32 run[3] = {1, 1, 0};             // ids defined by the chunks fitted
  const char* misfit = nullptr;
  std::atomic<u64> nlate{0};
  std::atomic<u64> begun{0};          // 1 + the last chunk that a thread is at
  std::atomic<u32> starts{0};         // how many chunks have claimed their first rows

  void fit() {
    if (!fitting.run([&] { return is_next(nfit, PARSED); }, [&] { return fit_next(); })) failed.store(true);
  }
  bool fit_next() {
    if (misfit) return false;
    Chunk& ck = chunks[nfit.load()];
    ck.row_base = run[2];
    for (int k = 0; k < 3; k++) {
      if (ck.known[k]) {
        if (ck.first[k] != run[k]) misfit = "ids out of order";
        run[k] = ck.next[k];
      } else if (ck.pend[k] > run[k]) {
        misfit = "reference to a later row";
      }
    }
    for (int k = 0; k < 3; k++) g_fitted[k].store(run[k]);
    for (u64 i = nfit.load() + 1; i < begun.load(); i++) {
      for (int k = 0; k < 3; k++) {
        const u32 from = chunks[i].from[k].load();
        if (from && from <= run[k]) misfit = "ids out of order";
      }
    }
    if (misfit) return false;
    if (ck.known[1]) {
      for (u32 i = ck.first[1]; i < ck.next[1]; i++) {
        const LevelEnt& l = G.levels[i];
        if (!(get_field(G.level_flags[i]) & LV_READY))
          put_field(G.level_flags[i], Worker::level_attrs(l.kind, l.a, l.b));
      }
    }
    nfit.fetch_add(1);
    return true;
  }
  // Finish the late rows of chunks that are fitted, if there are any.
  void settle(Vec<u32>& stack) {
    for (;;) {
      u64 i = next_settle.load();
      if (i >= nfit.load()) return;
      if (!next_settle.compare_exchange_weak(i, i + 1)) continue;
      Vec<u32>& late = chunks[i].late;
      nlate.fetch_add(late.n, std::memory_order_relaxed);
      finish_list(late.d, late.n, [&](u32 id) { settle_row(id, stack); });
      late.release();
      parsed[i].store(SETTLED);
    }
  }

  // Read [off, off + want) into w.buf, zero padded. Returns the byte count.
  size_t fill(Worker& w, u64 off, size_t want, size_t keep) {
    if (off + want > size) want = (size_t)(size - off);
    w.buf.reserve(keep + want + PAD);
    size_t got = 0;
    while (got < want) {
      ssize_t r = pread(fd, w.buf.d + keep + got, want - got, (off_t)(off + got));
      if (r < 0) decline("cannot read the export");
      if (r == 0) break;
      got += (size_t)r;
    }
    memset(w.buf.d + keep + got, 0, PAD);
    return got;
  }

  // The rows and the table of copies are looked at before they are written, and
  // several threads write to one page. So the pages are made beforehand, and who
  // comes too early waits: see populate_pages for what it costs to look where
  // there is no page yet. The last row and the last name of the file say how many
  // there will be. This is only to have the memory ready: nothing depends on it.
  struct Piece { u8* p; size_t bytes; u32 made; size_t large; };   // large: bytes on large pages
  struct Pieces : Vec<Piece> {
    std::atomic<u32> next{0};
    std::atomic<u32> whole{0};   // all before this one are made
    static const size_t STEP = (size_t)16 << 20;
    // They end where a large page would.
    void add(void* p, size_t bytes) {
      const uintptr_t end = (uintptr_t)p + bytes;
      for (uintptr_t at = (uintptr_t)p, to; at < end; at = to) {
        to = (at / STEP + 1) * STEP;
        if (to > end) to = end;
        push(Piece{(u8*)at, (size_t)(to - at), 0, 0});
      }
    }
    // The pages of one more; false if all are made or being made.
    bool make_one() {
      if (next.load(std::memory_order_relaxed) >= n) return false;
      const u32 i = next.fetch_add(1);
      if (i >= n) return false;
      d[i].large = populate_new_pages(d[i].p, d[i].bytes);
      __atomic_store_n(&d[i].made, 1u, __ATOMIC_RELEASE);
      return true;
    }
    // Until the first `count` are made.
    void wait(u64 count) {
      u32 i = whole.load(std::memory_order_acquire);
      if (LIKELY(i >= count || i == n)) return;
      while (i < count && i < n) {
        if (__atomic_load_n(&d[i].made, __ATOMIC_ACQUIRE)) i++;
        else if (next.load() > i || !make_one()) usleep(20);
      }
      for (u32 k = whole.load(); k < i && !whole.compare_exchange_weak(k, i);) {}
    }
  };
  Pieces tables, rows;     // what is written all over from the start; and what is filled from one end
  u64 names_there = 0;     // names in the file, if they are known
  u64 rows_there = 0;
  std::atomic<u32> rows_met{0};      // up to here at least they are numbered in what is parsed
  // About so many pieces hold the rows of the chunks before the one that is `more`
  // after ci. The average alone will not do: in some files the rows stand closer
  // together at the start.
  u64 pieces_for(u64 ci, u64 more) const {
    const u64 each = rows_there / nchunks + 1, met = rows_met.load(std::memory_order_relaxed) / each;
    return ((ci > met ? ci : met) + more) * each * sizeof(Row) / Pieces::STEP + 2;
  }
  void plan_memory(Worker& w) {
    const size_t tail = 65536;
    const u64 from = size > tail ? size - tail : 0;
    const size_t have = fill(w, from, tail, 0);
    auto last = [&](const char* key, size_t len, u64 other, u64 most) {
      for (size_t i = have; i-- > 0;) {
        if (memcmp(w.buf.d + i, key, len) != 0) continue;
        u64 v = 0;
        for (const u8* p = w.buf.d + i + len; *p >= '0' && *p <= '9' && v < most; p++) v = v * 10 + (*p - '0');
        return v < most ? v + 1 : most;
      }
      return other;
    };
    rows_there = last("\"ie\":", 5, size / 60, G.node_cap);
    names_there = last("{\"in\":", 6, 0, G.name_cap);
    tables.add((void*)g_copies.slot, g_copies.bytes);
    tables.add((void*)g_lists.slot, (size_t)(g_lists.mask + 1) * 8);
    tables.add((void*)g_params.slot, (size_t)(g_params.mask + 1) * 8);
    // Large pages are worth most where one looks all over the place, and they are
    // made faster than so many small ones. So all rows ask for them, until Linux tries
    // too often in vain to put some together: see mind_large_pages. It is the first
    // rows that matter most, and they get theirs first: they are what the rest of the
    // file is made of. In Mathlib three of four reads of a row whose page is not known
    // to the processor go to the first eighth.
    const size_t all = (size_t)rows_there * sizeof(Row);
    want_large_pages((void*)G.nodes.p, all);
    g_times.rows = all;
    rows.add((void*)G.nodes.p, all);
    if (!names_there) return;
    make_name_index(names_there);
    g_name_room = (G.name_index_mask >> 2) * 3;
    tables.add((void*)G.name_index, ((size_t)G.name_index_mask + 1) * 8);
    tables.add((void*)G.names, (size_t)names_there * sizeof(NameEnt));
  }

  // For the report: which rows are on large pages.
  void tell_pages() const {
    u64 part[32][2] = {}, at = 0;
    Times::Stretch now[2];
    for (u32 i = 0; i < rows.n; i++) {
      const Piece& x = rows.d[i];
      for (u64 k = at * 32 / (g_times.rows + 1); k <= (at + x.bytes - 1) * 32 / (g_times.rows + 1); k++) {
        part[k][0] += x.bytes;
        part[k][1] += x.large;
      }
      g_times.rows_large += x.large;
      // The first and the last piece may be small ones, and end where no large page does.
      const bool is[2] = {x.large == 0, x.large == Pieces::STEP};
      for (int l = 0; l < 2; l++) {
        if (!is[l]) now[l] = {};
        else if (now[l].bytes == 0) now[l].at = at;
        if (is[l]) now[l].bytes += x.bytes;
        Times::Stretch& longest = l ? g_times.on_large : g_times.on_small;
        if (now[l].bytes > longest.bytes) longest = now[l];
      }
      at += x.bytes;
    }
    for (u32 k = 0; k < 32; k++) g_times.large_where[k] = (char)('0' + (part[k][0] ? part[k][1] * 9 / part[k][0] : 0));
  }

  // ---- a file on a disk (see Feed) ------------------------------------------
  // Is most of it there only, and not in the system's memory?
#if defined(__APPLE__) && defined(__FTLC__)
  bool on_disk() const { return false; }   // FTLC has no mincore there
#else
  bool on_disk() {
    const u32 LOOKS = 64;
    auto place = [&](u32 i) { return size / LOOKS * i & ~(u64)65535; };
    void* const m = mmap(nullptr, (size_t)size, PROT_READ, MAP_SHARED, fd, 0);
    if (m == MAP_FAILED) return false;
    u32 there = 0;
    for (u32 i = 0; i < LOOKS; i++) {
#ifdef __APPLE__
      char in = 1;
#else
      unsigned char in = 1;
#endif
      if (mincore((char*)m + place(i), 1, &in) != 0 || (in & 1)) there++;
    }
    munmap(m, (size_t)size);
#ifdef __linux__
    some_there = there && there < LOOKS;
    // Linux says "all of it" to who may not write to the file. Then ask for a
    // byte, but only if it can be had without waiting. (Not all file systems
    // know that question.)
    if (there == LOOKS) {
#ifdef __aarch64__
      const long PREADV2 = 287;
#else
      const long PREADV2 = 327;
#endif
      const int NOWAIT = 8;
      for (u32 i = 0; i < LOOKS; i++) {
        char byte;
        struct iovec io = {&byte, 1};
        if (syscall(PREADV2, fd, &io, 1L, (long)place(i), 0L, NOWAIT) < 0 && errno == EAGAIN) there--;
      }
    }
#endif
    g_times.there = there;
    g_times.looks = LOOKS;
    return there * 8 < LOOKS * 7;
  }
#endif

  bool cold = false;
  bool some_there = false;            // but some of it is in the system's memory
  bool look_first = false;            // testing: check all that is there, and then parse
  Feed feed;
  const Meanwhile* meanwhile = nullptr;
  bool in_table = false;              // G.decl_of_name has room for every name so far
  bool declared_twice = false;        // some name in it is
  std::atomic<u64> nplaced{0};        // chunks whose declarations are in their places
  InOrder placing;
  u32 ndecls = 0, ntasks = 0;         // of these chunks
  u64 nlets = 0, ncrefs = 0;          // as well
  std::atomic<u32> ready{0};          // records that may be checked

  // Nor has a let less than so much, or a constant or a literal.
  u64 most_lets() const { return size / 40 + 16; }
  u64 most_crefs() const { return size / 20 + 16; }
  void open_cold(const char* path) {
    // No declaration has less text than this.
    const u64 most = size / 50 + 16;
    if (most >= 0x7FFFFFFFull) decline("too many declarations");
    G.decl_cap = (u32)most;
    G.decls = (Decl*)reserve_pages((size_t)most * sizeof(Decl));
    G.tasks = (Task*)reserve_pages((size_t)most * sizeof(Task));
    G.lets = (u64*)reserve_pages((size_t)most_lets() * 8);
    G.crefs = (u64*)reserve_pages((size_t)most_crefs() * 8);
#ifdef __linux__
    if (some_there) feed.partly_there(fd, size);
#endif
    feed.open(path, fd, size);
  }
  // What is checked meanwhile needs to know which names there are.
  void begin_checking(const Meanwhile* m) {
    if (!m || !names_there) return;
    meanwhile = m;
    in_table = true;
    g_meanwhile = true;
    G.nnames = G.name_cap;
    G.nlevels = G.level_cap;
    G.nnodes = (u32)rows_there;
    G.decl_of_name = (u32*)reserve_pages((size_t)G.name_cap * 4);
    memset(G.decl_of_name, 0xFF, (size_t)names_there * 4);
    memset(G.decl_of_name + (G.name_cap - WK_ROOM), 0xFF, (size_t)WK_ROOM * 4);
  }
  void place(Chunk& ck) {
    if ((u64)ndecls + ck.decls.n > G.decl_cap || (u64)ntasks + ck.tasks.n > G.decl_cap) decline("too many declarations");
    // If what was taken for the file's last name is not, nothing more is checked
    // meanwhile.
    if (ck.known[0] && ck.next[0] > names_there) in_table = false;
    for (u32 i = 0; i < ck.decls.n; i++) {
      Decl& d = G.decls[ndecls + i];
      d = ck.decls[i];
      d.task += ntasks;
      if (G.format < 32) derive_classic_flags(d);
      if (!in_table) continue;
      if (G.decl_of_name[d.name] != NONE) declared_twice = true;
      else __atomic_store_n(&G.decl_of_name[d.name], ndecls + i, __ATOMIC_RELEASE);
    }
    for (u32 i = 0; i < ck.tasks.n; i++) {
      Task& t = G.tasks[ntasks + i];
      t = ck.tasks[i];
      t.first += ndecls;
      if (t.rows_end == NONE) t.rows_end = ck.row_base;
    }
    if (nlets + ck.lets.n > most_lets() || ncrefs + ck.crefs.n > most_crefs()) decline("too many lets or constants");
    if (ck.lets.n) memcpy(G.lets + nlets, ck.lets.d, (size_t)ck.lets.n * 8);
    if (ck.crefs.n) memcpy(G.crefs + ncrefs, ck.crefs.d, (size_t)ck.crefs.n * 8);
    if (ck.quot) G.has_quot.store(true);
    ndecls += ck.decls.n;
    ntasks += ck.tasks.n;
    nlets += ck.lets.n;
    ncrefs += ck.crefs.n;
    ck.decls.release();
    ck.tasks.release();
    ck.lets.release();
    ck.crefs.release();
    if (in_table) ready.store(ntasks, std::memory_order_release);
  }
  // Put what the chunks declare in its place, in order, as soon as all rows
  // before are finished.
  void place() {
    bool some = false;
    placing.run([&] { return is_next(nplaced, SETTLED); }, [&] {
      place(chunks[nplaced.load()]);
      nplaced.fetch_add(1);
      return some = true;
    });
    if (some) feed.wake();
  }
  bool check_some(u32 t) {
    const u32 n = ready.load(std::memory_order_acquire);
    const u64 taken = feed.next_take.load(std::memory_order_relaxed);
    return n && meanwhile->step(t, n, taken < nchunks ? nchunks - taken : 0);
  }

  // To change from checking to parsing and back costs a thread what its caches
  // hold. So who parses goes on as long as there is something to parse, and who
  // checks goes on until more has piled up than those who parse will soon have
  // done.
  std::atomic<u32> nparsing{0};       // threads that parse
  bool may_go_on_checking() {
    if (nplaced.load(std::memory_order_relaxed) == nchunks) return false;   // it all goes faster from now on
    const u64 many = 4 * ((u64)nparsing.load(std::memory_order_relaxed) + 1), most = (feed.nslots + 1) / 2;
    return !feed.many_here(many < most ? many : most);
  }

  // For main's report, by the thread that is about to parse the last chunk.
  void look_at_machine() {
    const u32 records = ready.load();
    const u64 lines = records ? (u64)G.tasks[records - 1].rows_end * sizeof(Row) / 64 : 0;
    if (!lines || lines >> 32) return;
    g_times.lone = lone_read(G.nodes.p, lines);
    g_times.clock = clock_rate();
  }

  void work_cold(u32 t) {
    meter::begin(t, meter::READING, meter::REST);
    Worker& w = *workers[t];
    while (tables.make_one()) {}
    Vec<u32> stack;
    bool parsing = true;
    nparsing.fetch_add(1);
    while (!failed.load(std::memory_order_relaxed)) {
      settle(stack);
      place();
      if ((look_first || (!parsing && may_go_on_checking())) && check_some(t)) continue;
      const u64 ci = feed.take();
      if (parsing != (ci < nchunks)) {
        parsing = !parsing;
        nparsing.fetch_add(parsing ? 1 : ~0u);
      }
      if (ci < nchunks) {
        meter::change(meter::TEXT);
        if (ci % 8 == 0) mind_large_pages();
        // The pages must be there when somebody comes: so well ahead of the parsing.
        while (rows.next.load(std::memory_order_relaxed) < pieces_for(ci, 64) && rows.make_one()) {}
        if (ci + 1 == nchunks && size >= HUGE_FILE) look_at_machine();
        const double t0 = now_seconds();
        parse_chunk(w, ci, &feed.slot(ci));
        w.parsed_for += now_seconds() - t0;
        meter::change(meter::REST);
        feed.give_back(ci);
      } else if (nplaced.load() == nchunks) {
        break;
      } else if (look_first || !check_some(t)) {
        feed.wait();
      }
    }
    feed.wake();
    meter::end();
  }

  void work(u32 t) {
    meter::begin(t, meter::READING, meter::TEXT);
    Worker& w = *workers[t];
    while (tables.make_one()) {}
    while (rows.make_one()) {}
    Vec<u32> stack;
    for (;;) {
      settle(stack);
      const u64 ci = next_chunk.fetch_add(1);
      if (ci >= nchunks || failed.load(std::memory_order_relaxed)) break;
      if (ci % 8 == 0) mind_large_pages();
      parse_chunk(w, ci, nullptr);
    }
    meter::end();
  }

  // The lines that start in the chunk. `held`: where its text is, if it is there already.
  void parse_chunk(Worker& w, u64 ci, const Feed::Slot* held) {
    stall_chunk(ci);
    tables.wait(tables.n);
    rows.wait(pieces_for(ci, 1));
    Chunk& ck = chunks[ci];
    for (u64 n = begun.load(); n <= ci && !begun.compare_exchange_weak(n, ci + 1);) {}
    struct Done {   // however the chunk is left
      Reader& r;
      u64 ci;
      ~Done() {
        if (r.failed.load()) return;
        const u32 end = r.chunks[ci].next[2];
        r.chunks[ci].upto.store(end);
        for (u32 n = r.rows_met.load(); n < end && !r.rows_met.compare_exchange_weak(n, end);) {}
        r.parsed[ci].store(PARSED);
        r.fit();
      }
    } done{*this, ci};
    w.ck = &ck;
    w.claimed = w.others_from = 0;
    if (ci == 0) {
      ck.known[0] = ck.known[1] = ck.known[2] = true;
      ck.first[0] = ck.next[0] = 1;
      ck.first[1] = ck.next[1] = 1;
      ck.first[2] = ck.next[2] = 0;
      w.unfinished = 0;
    }
    const u64 stop = (ci + 1) * CHUNK < size ? (ci + 1) * CHUNK : size;
    // One byte before the chunk tells whether a line starts at its start.
    u64 to = ci == 0 ? 0 : ci * CHUNK - 1;   // the file has been read up to here,
    size_t have = 0;                         // the last bytes of it are in the buffer,
    bool found = ci == 0;                    // and there is the chunk's first line
    bool header = ci == 0;
    size_t want = PIECE;
    try {
      if (held) {
        // All is here, but for the end of a long last line.
        const u8* const text = held->text;
        const u64 from = held->from, end = from + held->have;
        const bool all = end >= size;
        if (!found) {
          const u64 last = stop < end ? stop : end;
          const u8* nl = to < last ? (const u8*)memchr(text + (to - from), '\n', (size_t)(last - to)) : nullptr;
          if (!nl) return;
          found = true;
          to = from + (u64)(nl + 1 - text);
        }
        u64 whole = end;
        if (!all) while (whole > to && text[whole - from - 1] != '\n') whole--;
        if (to < whole && to < stop) {
          w.data_end = text + (whole - from);
          w.at_file_end = all;
          w.parse(text + (to - from), text + ((whole < stop ? whole : stop) - from), header);
          header = false;
        }
        if (all || whole >= stop) return;
        to = whole;   // that line starts here
      }
      for (;;) {
        const size_t got = fill(w, to, want, FRONT + have);
        to += got;
        have += got;
        u8* const text = w.buf.d + FRONT;
        const bool all = got == 0 || to >= size;
        // Lines that start before `own` are the chunk's.
        const size_t own = (size_t)(stop - (to - have));
        size_t at = 0;
        if (!found) {
          const u8* nl = (const u8*)memchr(text, '\n', have < own ? have : own);
          if (!nl) {
            if (all || have >= own) break;   // no line starts in this chunk
            have = 0;
            continue;
          }
          found = true;
          at = (size_t)(nl + 1 - text);
        }
        size_t whole = have;   // the end of the last line that is here to its end
        if (!all) while (whole > at && text[whole - 1] != '\n') whole--;
        if (at < whole && at < own) {
          w.data_end = text + whole;
          w.at_file_end = all;
          w.parse(text + at, text + (whole < own ? whole : own), header);
          header = false;
        }
        if (all || whole >= own) break;
        have -= whole;
        memmove(text, text + whole, have);
        want = have > PIECE ? have : PIECE;   // a long line is not to be looked through many times
      }
    } catch (const ParseError&) {
      ck.failed = true;
      failed.store(true);
    }
  }
};

// Claims rows from `row` on, the next to be written, if there are any before the
// next chunk's.
NOINLINE void Worker::claim(u32 row) {
  Reader& R = *reader;
  const u32 most = cap(2) - row, step = claim_step();
  u32 end = row + (most < step ? most : step);
  const bool begins = !claimed;
  if (begins) {
    ck->upto.store(end);
    ck->from[2].store(row + 1);
    R.starts.fetch_add(1);
    stall(true);
  }
  for (bool first = begins;; first = false) {
    const u32 now = R.starts.load();
    if (first || now != seen) others_from = look_around(row, first);
    seen = now;
    if (end > others_from) end = others_from;
    ck->upto.store(end);
    stall(true);
    if (R.starts.load() == now) break;
  }
  claimed = end;
}
// Where the next chunk begins after this one's rows. The numbers of a file only
// grow, and so do the first ones of its chunks.
u32 Worker::look_around(u32 row, bool begins) {
  Reader& R = *reader;
  const u32 first = ck->first[2];
  u32 next = cap(2);
  u64 i = R.nfit.load();
  if (begins && first < g_fitted[2].load()) bad();
  for (; i < R.begun.load(); i++) {
    const Chunk& other = R.chunks[i];
    const u32 from = other.from[2].load();
    if (&other == ck || !from) continue;
    const u32 at = from - 1;
    if (at == first || (at > first) != (&other > ck)) bad();
    if (at > first) {
      if (at < row) bad();
      if (at < next) next = at;
      continue;
    }
    // One that began after this one has seen where this one begins.
    if (!begins) continue;
    for (u32 looks = 1;; looks++) {
      const bool parsed = R.parsed[i].load() != 0;
      if (other.upto.load() <= first) break;
      if (parsed || R.failed.load()) bad();
      if (looks % 64 == 0) sched_yield();
    }
  }
  return next;
}

}  // namespace

#ifdef PLU_DEBUG
// All that was found out about the rows, worked out once more in the plainest way.
// With PLU_ROWS=1 also for a large file; then it says how many of them are copies.
struct PlainPart {
  u32 id;
  u32 up;   // 1: under the row's binder
};
u32 plain_parts(const Row& n, PlainPart* p) {
  switch (node_tag(n.w)) {
    case T_APP: p[0] = {n.a, 0}; p[1] = {n.b, 0}; return 2;
    case T_LAM: case T_PI: p[0] = {n.a, 0}; p[1] = {n.b, 1}; return 2;
    case T_LET: p[0] = {n.a, 0}; p[1] = {n.b, 0}; p[2] = {n.c, 1}; return 3;
    case T_PROJ: p[0] = {n.c, 0}; return 1;
    case T_MDATA: p[0] = {n.a, 0}; return 1;
    default: return 0;
  }
}
void check_row(u32 id) {
  const u64 MORE = (u64)HI_MORE << SUP_BITS, LAST = MORE >> 1;   // the last variable that has a bit
  auto first = [](u32 x) { const Row& r = G.nodes[x]; return node_tag(r.w) == T_BVAR ? VARIABLE : r.w & F_COPY ? r.rep : x; };
  auto lparam = [](u32 level) { return G.level_flags[level] & LV_PARAM ? F_LPARAM : 0; };
  const Row& n = G.nodes[id];
  const u32 tag = node_tag(n.w);
  const u64 own = mask_of(id);
  CHECK(n.w & F_READY);
  CHECK(((node_sup(n.w) & SUP_OVF) != 0) == (n.hi != 0));
  PlainPart p[3], q[3];
  const u32 k = plain_parts(n, p);
  u64 m[3] = {}, all = 0;
  u32 flags = 0;
  for (u32 i = 0; i < k; i++) {
    const u64 x = mask_of(p[i].id);
    CHECK(G.nodes[p[i].id].w & F_READY);
    m[i] = (x & ~MORE) >> p[i].up;
    all |= m[i] | (x & MORE);
    flags |= G.nodes[p[i].id].w & F_LPARAM;
  }
  if (tag == T_BVAR) all = n.a < SUP_KNOWN ? (u64)1 << n.a : MORE;
  if (tag == T_SORT) flags = lparam(n.a);
  if (tag == T_CONST)
    for (u32 i = 1, *us = (u32*)const_levels(n); i <= us[0]; i++) flags |= lparam(us[i]);
  CHECK((n.w & F_LPARAM) == flags);
  // Who reads variables beyond the known ones may count as reading the last of these too.
  CHECK((own | (own & MORE ? LAST : 0)) == (all | (all & MORE ? LAST : 0)));
  if (!(n.w & F_COPY)) return;
  CHECK(is_row(n.rep));
  const Row& o = G.nodes[n.rep];
  CHECK((o.w & F_READY) && !(o.w & F_COPY) && node_tag(o.w) == tag);
  u64 u = own, v = mask_of(n.rep);
  CHECK(u && k && !((u | v) & MORE));
  CHECK(tag != T_PROJ || (o.a == n.a && o.b == n.b));
  plain_parts(o, q);
  u64 theirs[3] = {};
  for (u32 i = 0; i < k; i++) {
    const u64 x = mask_of(p[i].id), y = mask_of(q[i].id);
    CHECK(first(p[i].id) == first(q[i].id));
    CHECK(!p[i].up || (x & 1) == (y & 1));
    theirs[i] = y >> q[i].up;
  }
  // One variable after the other: do the same parts read it?
  for (; u && v; u &= u - 1, v &= v - 1)
    for (u32 i = 0; i < k; i++) CHECK((m[i] >> __builtin_ctzll(u) & 1) == (theirs[i] >> __builtin_ctzll(v) & 1));
  CHECK(!u && !v);
}
void check_rows(int threads) {
  std::atomic<u32> next{0};
  std::atomic<u64> copies{0};
  run_parallel(threads, [&](int) {
    u64 mine = 0;
    for (u32 at; (at = next.fetch_add(4096)) < G.nnodes;)
      for (u32 i = at; i < G.nnodes && i < at + 4096; i++) {
        check_row(row_at(i));
        mine += (G.nodes[row_at(i)].w & F_COPY) != 0;
      }
    copies.fetch_add(mine);
  });
  if (getenv("PLU_ROWS")) fprintf(stderr, "%u rows are right, %llu of them are copies\n", G.nnodes, (unsigned long long)copies.load());
}
#endif

int read_export(const char* path, int threads, bool verbose, const Meanwhile* meanwhile) {
  double t0 = now_seconds();
  Reader R;
  R.fd = open(path, O_RDONLY);
  if (R.fd < 0) {
    fprintf(stderr, "cannot open %s\n", path);
    _exit(EXIT_DECLINE);
  }
  struct stat st;
  if (fstat(R.fd, &st) != 0) decline("cannot stat the export");
  R.size = (u64)st.st_size;
  G.file_size = R.size;
  if (threads < 1) threads = 1;
  if (R.size >= LARGE_FILE || getenv("PLU_POOL")) expect_large_file();   // PLU_POOL: testing
  if (R.size >= LARGE_FILE) {
    meter::expect(R.size >= HUGE_FILE);
    g_times.at_first = memory_counts();
    g_times.free_at_first = memory_free();
    g_times.ready_at_first = large_pages_ready();
  }

  // Capacities follow from the shortest possible row of each kind.
  u64 ncap = R.size / 30 + 160, lcap = R.size / 18 + 16, ecap = R.size / 17 + 16;
  if (ncap >= 0x3FFFFFFFull || lcap >= 0x7FFFFFFFull) decline("export too large");
  if (ecap > ROWS_MAX) ecap = ROWS_MAX;
  G.name_cap = (u32)ncap;
  G.level_cap = (u32)lcap;
  G.node_cap = (u32)ecap;
  G.names = (NameEnt*)reserve_pages((size_t)ncap * sizeof(NameEnt));
  G.levels = (LevelEnt*)reserve_pages((size_t)lcap * sizeof(LevelEnt));
  G.nodes.p = (Row*)reserve_pages((size_t)ecap * sizeof(Row), false);   // see plan_memory
  g_copies.open(R.size);
  g_lists.open(R.size);
  g_params.open(R.size / 64);
  G.names[0].pre = 0;
  G.names[0].len_kind = 0;
  G.names[0].str = (const u8*)"";
  G.levels[0].kind = L_ZERO;
  G.level_flags = (u8*)reserve_pages((size_t)lcap);
  G.level_flags[0] = LV_READY;
  if (const char* m = getenv("PLU_READER")) g_general_only = strcmp(m, "general") == 0;

  R.nchunks = (R.size + CHUNK - 1) / CHUNK;
  if ((u64)threads > R.nchunks) threads = R.nchunks ? (int)R.nchunks : 1;
  for (int t = 0; t < threads; t++) {
    R.workers.push_back(new Worker());
    R.workers[(size_t)t]->reader = &R;
  }
  R.chunks = new Chunk[R.nchunks ? R.nchunks : 1];
  R.parsed = new std::atomic<u8>[R.nchunks ? R.nchunks : 1]();

  // The header decides the format before anything else is parsed. A file of
  // no bytes has none: it is the empty environment.
  if (R.size != 0) {
    Worker& w = *R.workers[0];
    size_t want = 65536;
    size_t have;
    const u8* nl;
    for (;;) {
      have = R.fill(w, 0, want, 0);
      nl = (const u8*)memchr(w.buf.d, '\n', have);
      if (nl || have >= R.size) break;
      want *= 4;
    }
    const u8* end = nl ? nl : w.buf.d + have;
    w.data_end = w.buf.d + have;
    int fmt;
    try {
      fmt = header_format(w, w.buf.d, end);
    } catch (const ParseError&) {
      if (looks_like_31(w.buf.d, end)) decline("the first line is not a well-formed header; Lean 4.37 does not read it");
      if (verbose) fprintf(stderr, "rejected: the first line is not a well-formed header\n");
      return EXIT_REJECT;
    }
    if (fmt == 0) decline("unknown export format version");
    G.format = fmt;
  }

  if (R.nchunks > 1) {
    // PLU_COLD: 0 never read as from a disk, 1 always; testing: 2 and 3 check
    // all records that are there before more is parsed.
    const char* const how = getenv("PLU_COLD");
    R.cold = how ? how[0] != '0' : R.size >= LARGE_FILE && R.on_disk();
    R.look_first = how && how[0] > '1';
    if (how) R.some_there = true;
  }
  if (R.cold) R.open_cold(path);
  if (R.nchunks > 1) R.plan_memory(*R.workers[0]);
  if (R.cold) {
    R.begin_checking(meanwhile);
    auto work = [&](u32 t) { R.work_cold(t); };
    if (meanwhile) meanwhile->run((u32)threads, [](void* f, u32 t) { (*(decltype(work)*)f)(t); }, &work);
    else run_parallel(threads, work);
    R.feed.close();
  } else {
    run_parallel(threads, [&](int t) { R.work((u32)t); });
  }
  close(R.fd);
  g_lists.close();
  g_params.close();
  double t1 = now_seconds();
  R.tell_pages();
  g_times.bytes = R.size;
  g_times.from_disk = R.cold;
  g_times.last_chunk = R.feed.last_at;
  g_times.read = t1;
  if (R.size >= LARGE_FILE) g_times.when_read = memory_counts();
  g_times.disk = R.feed.waited;
  g_times.room = R.feed.no_room;
  for (const Worker* w : R.workers) g_times.parse += w->parsed_for;

  if (R.misfit || R.failed.load()) {
    if (verbose) fprintf(stderr, "rejected: %s\n", R.misfit ? R.misfit : "malformed export");
    return EXIT_REJECT;
  }
  CHECK(R.nfit.load() == R.nchunks);   // nothing is known of a chunk that is not fitted
  const u32* run = R.run;
  u64 ndecls = 0, ntasks = 0, lines = 0;
  for (u64 i = 0; i < R.nchunks; i++) {
    const Chunk& ck = R.chunks[i];
    ndecls += ck.decls.n;
    ntasks += ck.tasks.n;
    lines += ck.lines;
    G.bare_blocks |= ck.bare;
    if (ck.quot) G.has_quot.store(true);
  }
  if (R.cold) ndecls = R.ndecls, ntasks = R.ntasks;
  if (ndecls >= 0x7FFFFFFFull) decline("too many declarations");
  G.nnames = run[0];
  G.nlevels = run[1];
  G.nnodes = run[2];
  G.nlines = lines;
  G.ndecls = (u32)ndecls;
  G.ntasks = (u32)ntasks;
  // The last of the late rows. From here on every row has its attributes, and
  // rows do not change.
  run_parallel(R.next_settle.load() < R.nchunks ? threads : 1, [&](int) {
    Vec<u32> stack;
    R.settle(stack);
  });
  g_meanwhile = false;
#ifdef PLU_DEBUG
  if (G.nnodes < (1u << 20) || getenv("PLU_ROWS")) check_rows(threads);
#endif
  const u64 nlate = R.nlate.load();
  for (u32 i = 0; i < G.nlevels; i++) G.level_flags[i] &= LV_PARAM;
  Spare spare((u8*)g_copies.slot, g_copies.bytes);
  if (!R.cold) {
    G.decls = (Decl*)spare.take((size_t)ndecls * sizeof(Decl));
    G.tasks = (Task*)spare.take((size_t)ntasks * sizeof(Task));
    std::vector<u64> dbase(R.nchunks + 1), tbase(R.nchunks + 1);
    u64 d = 0, tk = 0;
    for (u64 i = 0; i < R.nchunks; i++) {
      dbase[i] = d;
      tbase[i] = tk;
      d += R.chunks[i].decls.n;
      tk += R.chunks[i].tasks.n;
    }
    std::atomic<u64> nextc{0};
    run_parallel(threads, [&](int) {
      for (;;) {
        u64 i = nextc.fetch_add(1);
        if (i >= R.nchunks) break;
        Chunk& ck = R.chunks[i];
        for (u32 j = 0; j < ck.decls.n; j++) {
          Decl& dd = G.decls[dbase[i] + j];
          dd = ck.decls[j];
          dd.task += (u32)tbase[i];
          if (G.format < 32) derive_classic_flags(dd);
        }
        for (u32 j = 0; j < ck.tasks.n; j++) {
          Task& tt = G.tasks[tbase[i] + j];
          tt = ck.tasks[j];
          tt.first += (u32)dbase[i];
          if (tt.rows_end == NONE) tt.rows_end = ck.row_base;
        }
        ck.decls.release();
        ck.tasks.release();
      }
    });
  }

  // The lists of all chunks together, in order of expression id: the binder
  // names of lets, and the rows that name a constant or are a literal.
  if (R.cold) {
    if (R.nlets >= 0xFFFFFFF0ull) decline("too many lets");
    G.nlets = (u32)R.nlets;
    G.ncrefs = R.ncrefs;
  } else {
    std::vector<u64> lets((size_t)R.nchunks + 1), crefs((size_t)R.nchunks + 1);
    for (u64 i = 0; i < R.nchunks; i++) {
      lets[i + 1] = lets[i] + R.chunks[i].lets.n;
      crefs[i + 1] = crefs[i] + R.chunks[i].crefs.n;
    }
    if (lets[R.nchunks] >= 0xFFFFFFF0ull) decline("too many lets");
    G.nlets = (u32)lets[R.nchunks];
    G.ncrefs = crefs[R.nchunks];
    G.lets = (u64*)spare.take(((size_t)G.nlets + 1) * 8);
    G.crefs = (u64*)spare.take(((size_t)G.ncrefs + 1) * 8);
    std::atomic<u64> nextc{0};
    run_parallel(threads, [&](int) {
      for (u64 i; (i = nextc.fetch_add(1)) < R.nchunks;) {
        Chunk& ck = R.chunks[i];
        if (ck.lets.n) memcpy(G.lets + lets[i], ck.lets.d, (size_t)ck.lets.n * 8);
        if (ck.crefs.n) memcpy(G.crefs + crefs[i], ck.crefs.d, (size_t)ck.crefs.n * 8);
        ck.lets.release();
        ck.crefs.release();
      }
    });
  }

  // Do two ids have one spelling?
  if ((u64)G.nnames + 128 <= g_name_room && !g_name_index_bad.load()) {
    for (u64 i = 0; i < R.nchunks; i++)
      for (u64 x : R.chunks[i].twins) G.dup_names |= name_ent_eq(G.names[x >> 32], G.names[(u32)x]);
  } else {
    // A small file, or not as it was thought to be: the names are indexed now.
    if (G.name_index) release_pages(G.name_index, ((size_t)G.name_index_mask + 1) * 8);
    make_name_index(G.nnames);
    std::atomic<u32> nexti{1};
    std::atomic<bool> dup{false};
    run_parallel(threads, [&](int) {
      for (;;) {
        u32 lo = nexti.fetch_add(4096);
        if (lo >= G.nnames) break;
        u32 hi = lo + 4096 < G.nnames ? lo + 4096 : G.nnames;
        for (u32 i = lo; i < hi; i++) {
          if (name_index_insert(i) != NONE) dup.store(true);
        }
      }
    });
    G.dup_names = dup.load();
  }
#ifdef PLU_DEBUG
  for (u32 i = 1; i < G.nnames; i++) {
    const NameEnt& e = G.names[i];
    const u32 at = name_kind(e) == NK_NUM ? find_name_num(e.pre, e.num) : name_kind(e) == NK_STR ? find_name_str(e.pre, e.str, name_len(e)) : i;
    CHECK(at == i || (at != NONE && G.dup_names));
  }
#endif
  if (G.dup_names) {
    // Two ids spell the same name. Rewrite every use to the first such id, so
    // that from here on equal ids mean equal names.
    Vec<u32> canon;
    canon.resize(G.nnames);
    memset(G.name_index, 0, ((size_t)G.name_index_mask + 1) * 8);
    canon[0] = 0;
    for (u32 i = 1; i < G.nnames; i++) {
      G.names[i].pre = canon[G.names[i].pre];
      u32 prev = name_index_insert(i);
      canon[i] = prev == NONE ? i : prev;
    }
    for (u32 i = 0; i < G.nnodes; i++) {
      Row& n = G.nodes[row_at(i)];
      switch (node_tag(n.w)) {
        case T_CONST: case T_PROJ: n.a = canon[n.a]; break;
        case T_LAM: case T_PI: n.c = canon[binder_name(n)] | (binder_info(n) << 30); break;
        default: break;
      }
    }
    for (u32 i = 1; i < G.nlevels; i++) {
      if (G.levels[i].kind == L_PARAM) G.levels[i].a = canon[G.levels[i].a];
    }
    for (u32 i = 0; i < G.nlets; i++) {
      G.lets[i] = (G.lets[i] & 0xFFFFFFFF00000000ull) | canon[(u32)G.lets[i]];
    }
    for (u64 i = 0; i < G.ncrefs; i++) {
      u32 nm = (u32)G.crefs[i];
      if (nm < CREF_BYTES) G.crefs[i] = (G.crefs[i] & 0xFFFFFFFF00000000ull) | canon[nm];
    }
    for (u32 i = 0; i < G.ndecls; i++) {
      Decl& d = G.decls[i];
      d.name = canon[d.name];
      u32* lps = (u32*)d.lps;
      for (u32 j = 0; j < d.nlp; j++) lps[j] = canon[lps[j]];
      u32* x = (u32*)d.ext;
      if (d.kind == DK_CTOR) d.n1 = canon[d.n1];
      if (x) {
        u32 nall = x[0];
        for (u32 j = 1; j <= nall; j++) x[j] = canon[x[j]];
        if (d.kind == DK_INDUCT) {
          u32* c = x + 1 + nall;
          for (u32 j = 1; j <= c[0]; j++) c[j] = canon[c[j]];
        } else if (d.kind == DK_REC) {
          u32* r = x + 1 + nall;
          for (u32 j = 0; j < r[0]; j++) r[1 + 3 * j] = canon[r[1 + 3 * j]];
        }
      }
    }
  }

  // Names the kernel refers to by spelling get ids of their own.
  add_wellknown_names();

  // Declarations by name; a name may be declared once. While the file was read
  // this was noted already, unless there was nothing to check it for.
  if (R.in_table && !G.dup_names) {
    for (u32 i = run[0]; i < G.nnames; i++) G.decl_of_name[i] = NONE;
    if (R.declared_twice) {
      if (verbose) fprintf(stderr, "rejected: a name is declared twice\n");
      return EXIT_REJECT;
    }
#ifdef PLU_DEBUG
    u32 n = 0;
    for (u32 i = 0; i < G.nnames; i++)
      if (G.decl_of_name[i] != NONE) {
        CHECK(G.decls[G.decl_of_name[i]].name == i);
        n++;
      }
    CHECK(n == G.ndecls);
#endif
  } else {
    G.decl_of_name = (u32*)spare.take((size_t)G.nnames * 4);
    memset(G.decl_of_name, 0xFF, (size_t)G.nnames * 4);
    std::atomic<u32> nexti{0};
    std::atomic<bool> dup{false};
    run_parallel(threads, [&](int) {
      for (;;) {
        u32 lo = nexti.fetch_add(4096);
        if (lo >= G.ndecls) break;
        u32 hi = lo + 4096 < G.ndecls ? lo + 4096 : G.ndecls;
        for (u32 i = lo; i < hi; i++) {
          u32 expect = NONE;
          if (!__atomic_compare_exchange_n(&G.decl_of_name[G.decls[i].name], &expect, i, false,
                                           __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
            dup.store(true);
        }
      }
    });
    if (dup.load()) {
      if (verbose) fprintf(stderr, "rejected: a name is declared twice\n");
      return EXIT_REJECT;
    }
  }
  // Nobody needs the texts from the disk any more, or what is left of the table of
  // copies. Those who check will soon want new memory.
  if (R.size >= LARGE_FILE || R.cold) {
    const Range done[] = {R.feed.mem, spare.rest()};
    give_back_pages(done, 2, threads);
#ifdef PLU_DEBUG
    for (const Range& r : done) lock_pages(r);
#endif
    mind_large_pages(true);
  }
  double t2 = now_seconds();
  if (verbose) {
    fprintf(stderr,
            "read %.3fs + join %.3fs: %llu lines, %u names, %u levels, %u exprs (%llu settled late), %u decls, "
            "%u tasks, format 3.%d%s\n",
            t1 - t0, t2 - t1, (unsigned long long)lines, G.nnames, G.nlevels, G.nnodes,
            (unsigned long long)nlate, G.ndecls, G.ntasks, G.format == 31 ? 1 : 2,
            G.dup_names ? ", duplicate names merged" : "");
    if (R.cold)
      fprintf(stderr, "read from the disk%s by %u threads into %u places; the others had nothing to do for %.3fs, all together\n",
              R.feed.direct >= 0 ? " past the system's memory" : "", R.feed.nthreads, R.feed.nslots, R.feed.waited);
#ifdef PLU_DEBUG
    if (const u32 n = g_stalls.load()) fprintf(stderr, "held up %u times\n", n);
#endif
  }
  return 0;
}

#ifdef PLU_DEBUG
bool is_row(size_t row) { return row % 3 == 0 && row / 3 < G.node_cap; }
#endif

// ---------------------------------------------------------------------------
// For tests.

void store_digest(u64 out[2]) {
  u64 h = 0;
  auto word = [&](u64 x) {
    h = (h ^ x) * 0x9E3779B97F4A7C15ull;
    h ^= h >> 32;
  };
  auto words = [&](const u32* p, size_t n) {
    word(n);
    for (size_t i = 0; i < n; i++) word(p[i]);
  };
  auto bytes = [&](const u8* p, size_t n) {
    word(n);
    for (size_t i = 0; i < n; i++) word(p[i]);
  };
  for (u64 x : {(u64)G.format, (u64)G.nnames, (u64)G.nlevels, (u64)G.nnodes, (u64)G.ndecls, (u64)G.ntasks, G.nlines}) word(x);
  for (u32 i = 1; i < G.nnames; i++) {
    const NameEnt& e = G.names[i];
    word(e.pre);
    word(e.len_kind);
    if (name_kind(e) == NK_NUM) word(e.num);
    else bytes(e.str, name_len(e));
  }
  for (u32 i = 0; i < G.nlevels; i++)
    for (u32 x : {G.levels[i].kind, G.levels[i].a, G.levels[i].b, (u32)G.level_flags[i]}) word(x);
  for (u32 i = 0; i < G.nnodes; i++) {
    const Row& n = G.nodes[row_at(i)];
    word(n.w & ~F_COPY);
    word(n.hi);
    switch (node_tag(n.w)) {
      case T_CONST: {
        const u32* l = const_levels(n);
        word(n.a);
        words(l + 1, l[0]);
        break;
      }
      case T_STR: case T_BYTES: {
        const Str* s = (const Str*)node_ptr(n);
        bytes(s->s, s->len);
        break;
      }
      case T_NAT:
        if (n.w & F_X) word(bn_hash((const BN*)node_ptr(n)));
        else word(node_u64(n));
        break;
      default:
        word(n.a);
        word(n.b);
        if (node_tag(n.w) != T_APP) word(n.c);
        break;
    }
  }
  for (u32 i = 0; i < G.ndecls; i++) {
    const Decl& d = G.decls[i];
    for (u32 x : {d.name, d.type, d.value, (u32)d.kind, (u32)d.safety, (u32)d.hint, (u32)d.flags, d.height, d.task,
                  d.n1, d.n2, d.n3, d.n4})
      word(x);
    words(d.lps, d.nlp);
    if (!d.ext) continue;
    u32 n = 1 + d.ext[0];
    if (d.kind == DK_INDUCT) n += 1 + d.ext[n];
    if (d.kind == DK_REC) n += 1 + 3 * d.ext[n];
    words(d.ext, n);
  }
  for (u32 i = 0; i < G.ntasks; i++) {
    const Task& t = G.tasks[i];
    for (u32 x : {t.first, t.ntypes, t.nctors, t.nrecs, t.rows_end, (u32)t.kind}) word(x);
  }
  for (u32 i = 0; i < G.nlets; i++) word(G.lets[i]);
  for (u64 i = 0; i < G.ncrefs; i++) word(G.crefs[i]);
  out[0] = h;
  // Each row's class by its first row in the file.
  h = 0;
  Vec<u32> least;
  least.resize_zero(G.nnodes);
  for (u32 i = 0; i < G.nnodes; i++) {
    u32& x = least[row_number(first_copy(row_at(i)))];
    if (!x) x = i + 1;
    word(x);
  }
  out[1] = h;
}
