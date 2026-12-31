// Names and universe levels. See level.h.
#include "level.h"
#include <vector>
#include <algorithm>

void kfail(const char* msg) { throw KernelError{msg}; }

// ---------------------------------------------------------------------------
// Names.

static u64 name_hash(u32 pre, u32 len_kind, const u8* s, u64 v) {
  if ((len_kind >> 30) == NK_NUM) return hash3(pre, 0x6e756d, v);
  return hash_bytes(s, len_kind & 0x3FFFFFFFu, hash2(pre, len_kind >> 30));
}

void Names::reset() {
  loc.clear();
  if (tab.n) memset(tab.d, 0, (size_t)tab.n * 4);
}

void Names::grow() {
  u32 cap = tab.n ? tab.n * 2 : 64;
  tab.resize(cap);
  memset(tab.d, 0, (size_t)cap * 4);
  mask = cap - 1;
  for (u32 i = 0; i < loc.n; i++) {
    const NameEnt& e = loc[i];
    if (name_kind(e) == NK_PRIVATE) continue;
    u32 j = (u32)name_hash(e.pre, e.len_kind, e.str, e.num) & mask;
    while (tab[j]) j = (j + 1) & mask;
    tab[j] = i + 1;
  }
}

u32 Names::add(u32 pre, u32 len_kind, const u8* s, u64 v, u64 h) {
  if (!tab.n || (u64)(loc.n + 1) * 2 > tab.n) grow();
  u32 kind = len_kind >> 30, len = len_kind & 0x3FFFFFFFu;
  u32 j = (u32)h & mask;
  for (;;) {
    u32 x = tab[j];
    if (!x) break;
    const NameEnt& e = loc[x - 1];
    if (e.pre == pre && e.len_kind == len_kind &&
        (kind == NK_NUM ? e.num == v : memcmp(e.str, s, len) == 0))
      return G.nnames + x - 1;
    j = (j + 1) & mask;
  }
  NameEnt e;
  e.pre = pre;
  e.len_kind = len_kind;
  if (kind == NK_NUM) {
    e.num = v;
  } else {
    u8* k = (u8*)arena->alloc(len + 1);
    if (len) memcpy(k, s, len);
    e.str = k;
  }
  if ((u64)G.nnames + loc.n >= 0x3FFFFFFEull) decline("too many names");
  loc.push(e);
  tab[j] = loc.n;
  return G.nnames + loc.n - 1;
}

u32 Names::str(u32 pre, const u8* s, size_t n) {
  if (n > 0x3FFFFFFFu) decline("name too long");   // with what append_after puts to it
  if (pre < G.nnames) {
    u32 g = find_name_str(pre, s, n);
    if (g != NONE) return g;
  }
  u32 lk = (u32)n | (NK_STR << 30);
  return add(pre, lk, s, 0, name_hash(pre, lk, s, 0));
}

u32 Names::num(u32 pre, u64 v) {
  if (pre < G.nnames) {
    u32 g = find_name_num(pre, v);
    if (g != NONE) return g;
  }
  u32 lk = NK_NUM << 30;
  return add(pre, lk, nullptr, v, name_hash(pre, lk, nullptr, v));
}

u32 Names::priv(const char* s) {
  if ((u64)G.nnames + loc.n >= 0x3FFFFFFEull) decline("too many names");
  NameEnt e;
  e.pre = 0;
  e.len_kind = (u32)strlen(s) | (NK_PRIVATE << 30);
  e.str = (const u8*)s;
  loc.push(e);
  return G.nnames + loc.n - 1;
}

u32 Names::with_prefix(u32 pre, u32 like) {
  const NameEnt e = ent(like);
  if (name_kind(e) == NK_NUM) return num(pre, e.num);
  if (name_kind(e) == NK_STR) return str(pre, e.str, name_len(e));
  // a number beyond 64 bits, kept as its digits
  if (pre < G.nnames && e.pre == pre && like < G.nnames) return like;
  u32 lk = e.len_kind;
  return add(pre, lk, e.str, 0, name_hash(pre, lk, e.str, 0));
}

u32 Names::append_after(u32 n, const char* suffix) {
  size_t sl = strlen(suffix);
  if (n != 0) {
    const NameEnt e = ent(n);
    if (name_kind(e) == NK_STR) {
      u32 len = name_len(e);
      Vec<u8> buf;
      buf.append(e.str, len);
      buf.append((const u8*)suffix, sl);
      return str(e.pre, buf.d, buf.n);
    }
  }
  return str(n, (const u8*)suffix, sl);
}

u32 Names::append_index_after(u32 n, u64 idx) {
  char buf[32];
  snprintf(buf, sizeof buf, "_%llu", (unsigned long long)idx);
  return append_after(n, buf);
}

u32 Names::concat(u32 a, u32 b) {
  if (b == 0) return a;
  if (a == 0) return b;
  CHECK_STACK();
  u32 pre = ent(b).pre == 0 ? a : concat(a, ent(b).pre);
  return with_prefix(pre, b);
}

u32 Names::replace_prefix(u32 n, u32 prefix, u32 new_prefix) {
  if (n == prefix) return new_prefix;
  if (n == 0) return n;
  CHECK_STACK();
  u32 p = replace_prefix(ent(n).pre, prefix, new_prefix);
  return with_prefix(p, n);
}

bool Names::is_prefix_of(u32 a, u32 b) const {
  for (;;) {
    if (a == b) return true;
    if (b == 0) return false;
    b = ent(b).pre;
  }
}

int Names::cmp(u32 a, u32 b) const {
  if (a == b) return 0;
  if (a == 0) return -1;
  if (b == 0) return 1;
  const NameEnt& x = ent(a);
  const NameEnt& y = ent(b);
  // private names come first, in the order they were made
  bool xp = name_kind(x) == NK_PRIVATE, yp = name_kind(y) == NK_PRIVATE;
  if (xp || yp) return xp && yp ? (a < b ? -1 : 1) : xp ? -1 : 1;
  bool xnum = name_kind(x) != NK_STR, ynum = name_kind(y) != NK_STR;
  if (xnum != ynum) return xnum ? -1 : 1;
  CHECK_STACK();
  int c = cmp(x.pre, y.pre);
  if (c) return c;
  if (!xnum) {
    u32 lx = name_len(x), ly = name_len(y);
    int r = memcmp(x.str, y.str, lx < ly ? lx : ly);
    if (r) return r < 0 ? -1 : 1;
    return lx < ly ? -1 : lx > ly ? 1 : 0;
  }
  // numbers; one beyond 64 bits is kept as its digits
  bool xb = name_kind(x) == NK_BIGNUM, yb = name_kind(y) == NK_BIGNUM;
  if (!xb && !yb) return x.num < y.num ? -1 : x.num > y.num ? 1 : 0;
  if (xb != yb) return xb ? 1 : -1;
  u32 lx = name_len(x), ly = name_len(y);
  if (lx != ly) return lx < ly ? -1 : 1;
  int r = memcmp(x.str, y.str, lx);
  return r < 0 ? -1 : r > 0 ? 1 : 0;
}

// ---------------------------------------------------------------------------
// Levels: construction.

static const u32 MAX_DEPTH = 16777215;   // Lean panics beyond this

void Levels::init(Names* nm) {
  names = nm;
  imp = (u32*)reserve_pages((size_t)(G.nlevels + 1) * 4);
  // While the file is read nobody knows how many there will be.
  const u32 most = 1u << 18;
  populate_pages(imp, (size_t)((G.nlevels < most ? G.nlevels : most) + 1) * 4);
  reset();
}

void Levels::reset() {
  v.clear();
  norm.clear();
  sub_gen.clear();
  sub_val.clear();
  sub_obj.clear();
  gen = 0;
  exact = false;
  if (tab.n) memset(tab.d, 0, (size_t)tab.n * 4);
  else {
    tab.resize(1024);
    memset(tab.d, 0, 1024 * 4);
    mask = 1023;
  }
  // Forget the imports: clear only what was touched.
  for (u32 i = 0; i < imp_touched.n; i++) imp[imp_touched[i]] = 0;
  imp_touched.clear();
  memset(answers, 0, sizeof answers);
  zero = mk(L_ZERO, 0, 0);
  one = mk(L_SUCC, zero, 0);
}

void Levels::grow() {
  u32 cap = tab.n * 2;
  tab.resize(cap);
  memset(tab.d, 0, (size_t)cap * 4);
  mask = cap - 1;
  for (u32 i = 0; i < v.n; i++) {
    const LEnt& e = v[i];
    u32 j = (u32)hash3(e.kind, e.a, e.b) & mask;
    while (tab[j]) j = (j + 1) & mask;
    tab[j] = i + 1;
  }
}

Lv Levels::mk(u32 kind, u32 a, u32 b) {
  u32 j = (u32)hash3(kind, a, b) & mask;
  for (;;) {
    u32 x = tab[j];
    if (!x) break;
    const LEnt& e = v[x - 1];
    if (e.kind == kind && e.a == a && e.b == b) return x - 1;
    j = (j + 1) & mask;
  }
  LEnt e;
  e.kind = kind;
  e.a = a;
  e.b = b;
  u32 d = 0, p = 0;
  switch (kind) {
    case L_SUCC: d = depth(a) + 1; p = v[a].info & 1; break;
    case L_MAX: case L_IMAX: {
      u32 da = depth(a), db = depth(b);
      d = (da > db ? da : db) + 1;
      p = (v[a].info | v[b].info) & 1;
      break;
    }
    case L_PARAM: p = 1; break;
    default: break;
  }
  if (d > MAX_DEPTH) decline("universe level too deep");
  e.info = p | (d << 8);
  // The table has twice as many places at least, and counts them in 32 bits.
  if (v.n >= 0x3FFFFFF0u) decline("too many universe levels");
  v.push(e);
  tab[j] = v.n;
  if ((u64)v.n * 2 > tab.n) grow();
  return v.n - 1;
}

// A level can be some 16 million deep, which a few thousand lines suffice for. So
// whatever goes down one by calling itself looks at the stack.
Lv Levels::import(u32 gid) {
  u32 m = imp[gid];
  if (m) return m - 1;
  CHECK_STACK();
  const LevelEnt& g = G.levels[gid];
  Lv r;
  switch (g.kind) {
    case L_ZERO: r = zero; break;
    case L_SUCC: r = mk(L_SUCC, import(g.a), 0); break;
    case L_MAX: case L_IMAX: {
      Lv a = import(g.a);
      Lv b = import(g.b);
      r = mk(g.kind, a, b);
      break;
    }
    default: r = mk(L_PARAM, g.a, 0); break;
  }
  v[r].info |= v[r].info & LI_ROW ? LI_TWICE : LI_ROW;
  imp[gid] = r + 1;
  imp_touched.push(gid);
  return r;
}

bool Levels::is_explicit(Lv l) const { return v[base(l)].kind == L_ZERO; }

bool Levels::is_not_zero(Lv l) const {
  const LEnt& e = v[l];
  switch (e.kind) {
    case L_SUCC: return true;
    case L_MAX: CHECK_STACK(); return is_not_zero(e.a) || is_not_zero(e.b);
    case L_IMAX: return is_not_zero(e.b);
    default: return false;
  }
}

bool Levels::normalizes_to_zero(Lv l) const {
  const LEnt& e = v[l];
  switch (e.kind) {
    case L_ZERO: return true;
    case L_MAX: CHECK_STACK(); return normalizes_to_zero(e.a) && normalizes_to_zero(e.b);
    case L_IMAX: return normalizes_to_zero(e.b);
    default: return false;
  }
}

Lv Levels::mk_max(Lv l1, Lv l2) {
  if (is_explicit(l1) && is_explicit(l2)) return depth(l1) >= depth(l2) ? l1 : l2;
  if (l1 == l2) return l1;
  if (l1 == zero) return l2;
  if (l2 == zero) return l1;
  if (v[l2].kind == L_MAX && (v[l2].a == l1 || v[l2].b == l1)) return l2;
  if (v[l1].kind == L_MAX && (v[l1].a == l2 || v[l1].b == l2)) return l1;
  Lv b1 = base(l1), b2 = base(l2);
  if (b1 == b2) return offset(l1) > offset(l2) ? l1 : l2;
  return mk(L_MAX, l1, l2);
}

Lv Levels::mk_imax(Lv l1, Lv l2) {
  if (is_not_zero(l2)) return mk_max(l1, l2);
  if (l2 == zero) return l2;
  if (l1 == zero || l1 == one) return l2;
  if (l1 == l2) return l1;
  return mk(L_IMAX, l1, l2);
}

// ---------------------------------------------------------------------------
// Substitution.

void Levels::begin_subst(const u32* names_, const Lv* vals, u32 n, bool rows) {
  sub_names = names_;
  sub_vals = vals;
  sub_n = n;
  sub_rows = rows;
  gen++;
  if (gen == 0) {
    memset(sub_gen.d, 0, (size_t)sub_gen.n * 4);
    gen = 1;
  }
}

// Lean keeps a level if its parts are the very objects that they were, and otherwise
// builds it again with mk_max or mk_imax, which may write it shorter: `max c c` stays
// if c does, but it becomes c if c is a new object that says the same. Here two levels
// that say the same are one. So this follows which object Lean has. An object of the
// export is known by what it says, unless two rows say the same, or a new object does.
Levels::Same Levels::same(Lv was, Lv is, Obj obj) const {
  if (is != was || obj == MADE) return NO;
  if (obj == OWN) return YES;
  return sub_rows && !(v[is].info & (LI_TWICE | LI_MADE)) ? YES : MAYBE;
}

Lv Levels::subst(Lv l, Obj* obj) {
  *obj = OWN;
  if (!has_param(l)) return l;
  if (l < sub_gen.n && sub_gen[l] == gen) {
    *obj = (Obj)sub_obj[l];
    return sub_val[l];
  }
  CHECK_STACK();
  const LEnt e = v[l];
  Lv r = l;
  switch (e.kind) {
    case L_PARAM:
      for (u32 i = 0; i < sub_n; i++) {
        if (sub_names[i] != e.a) continue;
        r = sub_vals[i];
        // A parameter for itself is the row that names it: the kernel's own are
        // never put where a recursor is made from.
        if (r != l || (e.info & LI_TWICE)) *obj = GIVEN;
        break;
      }
      break;
    case L_SUCC: {
      Obj oa;
      const Lv a = subst(e.a, &oa);
      const Same sa = same(e.a, a, oa);
      if (sa == YES) break;
      r = succ(a);
      *obj = sa == NO ? MADE : GIVEN;
      v[r].info |= LI_MADE;
      break;
    }
    default: {
      Obj oa, ob;
      const Lv a = subst(e.a, &oa);
      const Lv b = subst(e.b, &ob);
      const Same sa = same(e.a, a, oa), sb = same(e.b, b, ob);
      if (sa == YES && sb == YES) break;
      r = e.kind == L_MAX ? mk_max(a, b) : mk_imax(a, b);
      if (sa != NO && sb != NO) {
        // It says what it did. Is it still the same object?
        if (r != l && exact) decline("a universe level that Lean may or may not write shorter");
        r = l;
        *obj = GIVEN;
        v[r].info |= LI_MADE;
      } else if (r == a) {
        *obj = oa;
      } else if (r == b) {
        *obj = ob;
      } else {
        *obj = MADE;
        v[r].info |= LI_MADE;
      }
      break;
    }
  }
  if (l >= sub_gen.n) {
    u32 want = v.n > l + 1 ? v.n : l + 1;
    sub_gen.resize_zero(want);
    sub_val.resize(want);
    sub_obj.resize(want);
  }
  sub_gen[l] = gen;
  sub_val[l] = r;
  sub_obj[l] = *obj;
  return r;
}

u32 Levels::undef_param(Lv l, const u32* ps, u32 n) const {
  if (!has_param(l)) return NONE;
  while (v[l].kind == L_SUCC) l = v[l].a;
  const LEnt& e = v[l];
  switch (e.kind) {
    case L_PARAM:
      for (u32 i = 0; i < n; i++) if (ps[i] == e.a) return NONE;
      return e.a;
    default: {
      CHECK_STACK();
      u32 r = undef_param(e.a, ps, n);
      return r != NONE ? r : undef_param(e.b, ps, n);
    }
  }
}

// ---------------------------------------------------------------------------
// Level.normalize.

static u32 ctor_rank(u32 kind) {
  // zero 0, param 1, (mvar 2,) succ 3, max 4, imax 5
  switch (kind) {
    case L_ZERO: return 0;
    case L_PARAM: return 1;
    case L_SUCC: return 3;
    case L_MAX: return 4;
    default: return 5;
  }
}

bool Levels::norm_lt(Lv l1, u64 k1, Lv l2, u64 k2) const {
  for (;;) {
    const LEnt& a = v[l1];
    if (a.kind == L_SUCC) { l1 = a.a; k1++; continue; }
    const LEnt& b = v[l2];
    if (b.kind == L_SUCC) { l2 = b.a; k2++; continue; }
    if ((a.kind == L_MAX && b.kind == L_MAX) || (a.kind == L_IMAX && b.kind == L_IMAX)) {
      if (l1 == l2) return k1 < k2;
      if (a.a != b.a) { l1 = a.a; l2 = b.a; }
      else { l1 = a.b; l2 = b.b; }
      k1 = k2 = 0;
      continue;
    }
    if (a.kind == L_PARAM && b.kind == L_PARAM) {
      if (a.a == b.a) return k1 < k2;
      return names->cmp(a.a, b.a) < 0;
    }
    if (l1 == l2) return k1 < k2;
    return ctor_rank(a.kind) < ctor_rank(b.kind);
  }
}

void Levels::max_args(Lv l, bool normalized, Vec<Lv>& out) {
  CHECK_STACK();
  if (v[l].kind == L_MAX) {
    Lv a = v[l].a, b = v[l].b;
    max_args(a, normalized, out);
    max_args(b, normalized, out);
  } else if (!normalized) {
    max_args(normalize(l), true, out);
  } else {
    out.push(l);
  }
}

Lv Levels::normalize(Lv l) {
  if (l < norm.n && norm[l]) return norm[l] - 1;
  CHECK_STACK();
  Lv r = normalize_core(l);
  if (l >= norm.n) norm.resize_zero(v.n > l + 1 ? v.n : l + 1);
  norm[l] = r + 1;
  return r;
}

Lv Levels::normalize_core(Lv l) {
  Lv u = base(l);
  u32 uk = v[u].kind;
  if (uk == L_ZERO || uk == L_PARAM) return l;   // already normalized
  u64 k = offset(l);
  if (uk == L_MAX) {
    Vec<Lv> lvls;
    Lv a = v[u].a, b = v[u].b;
    max_args(a, false, lvls);
    max_args(b, false, lvls);
    std::sort(lvls.begin(), lvls.end(), [&](Lv x, Lv y) { return norm_lt(x, 0, y, 0); });
    // the first level that is not an explicit numeral
    u32 first = 0;
    while (first < lvls.n && v[base(lvls[first])].kind == L_ZERO) first++;
    bool subsumed = false;
    if (first != 0) {
      u64 mx = offset(lvls[first - 1]);
      for (u32 i = first; i < lvls.n; i++) {
        if (offset(lvls[i]) >= mx) { subsumed = true; break; }
      }
    }
    u32 i = subsumed ? first : (first ? first - 1 : 0);
    Lv prev = base(lvls[i]);
    u64 prev_k = offset(lvls[i]);
    Lv result = zero;
    auto acc = [&](Lv p, u64 off) {
      Lv t = add_offset(p, off);
      result = result == zero ? t : mk(L_MAX, result, t);
    };
    for (i = i + 1; i < lvls.n; i++) {
      Lv curr = base(lvls[i]);
      u64 curr_k = offset(lvls[i]);
      if (curr != prev) acc(prev, k + prev_k);
      prev = curr;
      prev_k = curr_k;
    }
    acc(prev, k + prev_k);
    return result;
  }
  // imax
  Lv l1 = v[u].a, l2 = v[u].b;
  if (is_not_zero(l2)) return add_offset(normalize(mk(L_MAX, l1, l2)), k);
  Lv n1 = normalize(l1);
  Lv n2 = normalize(l2);
  Lv r;
  if (n2 == zero) r = zero;
  else if (n1 == zero) r = n2;
  else if (n1 == one) r = n2;
  else if (n1 == n2) r = n1;
  else r = mk(L_IMAX, n1, n2);
  return add_offset(r, k);
}

// ---------------------------------------------------------------------------
// The canonical form of Level.lean (namespace Canonical).

namespace {

struct CVar {
  u32 var;
  u64 off;
};
struct CNode {
  u64 cst = 0;
  std::vector<CVar> vars;
  bool empty() const { return cst == 0 && vars.empty(); }
};
struct CEntry {
  std::vector<u32> path;
  CNode node;
};

struct Canon {
  const Levels& L;
  const Names& N;
  std::vector<CEntry> m;   // sorted by path

  explicit Canon(const Levels& l) : L(l), N(*l.names) {}

  int cmp_path(const std::vector<u32>& a, const std::vector<u32>& b) const {
    size_t n = a.size() < b.size() ? a.size() : b.size();
    for (size_t i = 0; i < n; i++) {
      int c = N.cmp(a[i], b[i]);
      if (c) return c;
    }
    return a.size() < b.size() ? -1 : a.size() > b.size() ? 1 : 0;
  }
  // Index of path, or the place to insert it; *found says which.
  size_t find(const std::vector<u32>& path, bool* found) const {
    size_t lo = 0, hi = m.size();
    while (lo < hi) {
      size_t mid = (lo + hi) / 2;
      int c = cmp_path(m[mid].path, path);
      if (c == 0) { *found = true; return mid; }
      if (c < 0) lo = mid + 1;
      else hi = mid;
    }
    *found = false;
    return lo;
  }
  // subset cmp xs ys: is every element of xs in ys (both sorted)?
  bool subset(const std::vector<u32>& xs, const std::vector<u32>& ys) const {
    size_t i = 0, j = 0;
    while (i < xs.size()) {
      if (j == ys.size()) return false;
      int c = N.cmp(xs[i], ys[j]);
      if (c < 0) return false;
      if (c == 0) { i++; j++; }
      else j++;
    }
    return true;
  }
  // orderedInsert: false if v is already there.
  bool ordered_insert(u32 var, const std::vector<u32>& path, std::vector<u32>& out) const {
    out.clear();
    size_t i = 0;
    for (; i < path.size(); i++) {
      int c = N.cmp(var, path[i]);
      if (c == 0) return false;
      if (c < 0) break;
      out.push_back(path[i]);
    }
    out.push_back(var);
    for (; i < path.size(); i++) out.push_back(path[i]);
    return true;
  }
  static void add_var_list(std::vector<CVar>& l, const Names& N, u32 var, u64 k) {
    size_t i = 0;
    for (; i < l.size(); i++) {
      int c = N.cmp(var, l[i].var);
      if (c < 0) break;
      if (c == 0) {
        if (k > l[i].off) l[i].off = k;
        return;
      }
    }
    l.insert(l.begin() + (long)i, CVar{var, k});
  }
  void add_var(u32 var, u64 k, const std::vector<u32>& path) {   // modify: only if present
    bool f;
    size_t i = find(path, &f);
    if (f) add_var_list(m[i].node.vars, N, var, k);
  }
  void add_node(u32 var, u64 k, const std::vector<u32>& path) {
    bool f;
    size_t i = find(path, &f);
    if (!f) {
      CEntry e;
      e.path = path;
      e.node.vars.push_back(CVar{var, k});
      m.insert(m.begin() + (long)i, e);
    } else {
      add_var_list(m[i].node.vars, N, var, k);
    }
  }
  void add_const(u64 k, const std::vector<u32>& path) {
    if (k == 0 || (k == 1 && !path.empty())) return;
    bool f;
    size_t i = find(path, &f);
    if (!f) {
      CEntry e;
      e.path = path;
      e.node.cst = k;
      m.insert(m.begin() + (long)i, e);
    } else if (k > m[i].node.cst) {
      m[i].node.cst = k;
    }
  }

  // normalizeAux for the levels `imax u r`, u each of `lefts` from `from` on.
  // Lean goes through `imax u (imax x y)` as `imax u y` and `imax x y`, which
  // takes 2^n steps if n of them are nested. What is added to the form is only
  // ever a maximum, so that going through y once for both of them gives the same.
  std::vector<Lv> lefts;
  void aux_lefts(size_t from, const std::vector<u32>& path, u64 k) {
    const size_t end = lefts.size();
    for (size_t i = from; i < end; i++) aux(lefts[i], path, k);
  }
  void aux_imax(size_t from, Lv r, const std::vector<u32>& path, u64 k) {
    CHECK_STACK();
    const LEnt& e = L.v[r];
    switch (e.kind) {
      case L_ZERO: add_const(k, path); break;
      case L_SUCC:
        aux_lefts(from, path, k);
        aux(e.a, path, k + 1);
        break;
      case L_MAX:
        aux_imax(from, e.a, path, k);
        aux_imax(from, e.b, path, k);
        break;
      case L_IMAX:
        lefts.push_back(e.a);
        aux_imax(from, e.b, path, k);
        lefts.pop_back();
        break;
      default: {
        u32 var = e.a;
        std::vector<u32> p2;
        if (ordered_insert(var, path, p2)) {
          add_const(k, path);
          add_node(var, k, p2);
          aux_lefts(from, p2, k);
        } else {
          if (k != 0) add_var(var, k, path);
          aux_lefts(from, path, k);
        }
        break;
      }
    }
  }
  void aux(Lv l, const std::vector<u32>& path, u64 k) {
    CHECK_STACK();
    for (; L.v[l].kind == L_SUCC; l = L.v[l].a) k++;
    const LEnt& e = L.v[l];
    switch (e.kind) {
      case L_ZERO: add_const(k, path); break;
      case L_MAX: {
        Lv x = e.a, y = e.b;
        aux(x, path, k);
        aux(y, path, k);
        break;
      }
      case L_IMAX:
        lefts.push_back(e.a);
        aux_imax(lefts.size() - 1, e.b, path, k);
        lefts.pop_back();
        break;
      default: {
        u32 var = e.a;
        std::vector<u32> p2;
        if (ordered_insert(var, path, p2)) {
          add_const(k, path);
          add_node(var, k, p2);
        } else if (k != 0) {
          add_var(var, k, path);
        }
        break;
      }
    }
  }

  static std::vector<CVar> subsume_vars(const Names& N, const std::vector<CVar>& xs,
                                        const std::vector<CVar>& ys) {
    std::vector<CVar> out;
    size_t i = 0, j = 0;
    while (i < xs.size()) {
      if (j == ys.size()) {
        for (; i < xs.size(); i++) out.push_back(xs[i]);
        break;
      }
      int c = N.cmp(xs[i].var, ys[j].var);
      if (c < 0) {
        out.push_back(xs[i]);
        i++;
      } else if (c == 0) {
        if (!(xs[i].off <= ys[j].off)) out.push_back(xs[i]);
        i++;
        j++;
      } else {
        j++;
      }
    }
    return out;
  }
  static CNode subsume_by(const Names& N, bool same, CNode n1, const CNode& n2) {
    u64 mx = 0;
    for (const CVar& x : n2.vars) if (x.off > mx) mx = x.off;
    bool keep = n1.cst == 0 ||
                ((same || n1.cst > n2.cst) && (n2.vars.empty() || n1.cst > mx + 1));
    if (!keep) n1.cst = 0;
    if (same || n2.vars.empty()) return n1;
    n1.vars = subsume_vars(N, n1.vars, n2.vars);
    return n1;
  }
  CNode minimize(const std::vector<u32>& p1, CNode n1) const {
    for (const CEntry& e : m) {
      if (subset(e.path, p1)) n1 = subsume_by(N, p1.size() == e.path.size(), n1, e.node);
    }
    return n1;
  }
  void subsumption() {
    std::vector<CEntry> orig = m;
    for (const CEntry& e : orig) {
      CNode n = minimize(e.path, e.node);
      bool f;
      size_t i = find(e.path, &f);
      if (n.empty()) {
        if (f) m.erase(m.begin() + (long)i);
      } else if (f) {
        m[i].node = n;
      } else {
        CEntry ne;
        ne.path = e.path;
        ne.node = n;
        m.insert(m.begin() + (long)i, ne);
      }
    }
  }
  void normalize(Lv l) {
    std::vector<u32> path;
    aux(l, path, 0);
    subsumption();
  }
  bool equals(const Canon& o) const {
    if (m.size() != o.m.size()) return false;
    for (size_t i = 0; i < m.size(); i++) {
      const CEntry& a = m[i];
      const CEntry& b = o.m[i];
      if (a.path != b.path) return false;
      if (a.node.cst != b.node.cst || a.node.vars.size() != b.node.vars.size()) return false;
      for (size_t j = 0; j < a.node.vars.size(); j++) {
        if (a.node.vars[j].var != b.node.vars[j].var || a.node.vars[j].off != b.node.vars[j].off)
          return false;
      }
    }
    return true;
  }
  // NormLevel.le
  bool le(const Canon& o) const {
    for (const CEntry& e : m) {
      CNode n = e.node;
      bool done = false;
      for (const CEntry& f : o.m) {
        if (subset(f.path, e.path)) {
          n = subsume_by(N, false, n, f.node);
          if (n.empty()) { done = true; break; }
        }
      }
      if (!done) return false;
    }
    return true;
  }
};

}  // namespace

bool Levels::is_equiv(Lv a, Lv b) {
  if (a == b) return true;
  Lv an = normalize(a);
  Lv bn = normalize(b);
  if (an == bn) return true;
  Answer& known = answers[(((u64)an << 32 | bn) * 0x9E3779B97F4A7C15ull) >> 56];
  if (known.a == an && known.b >> 1 == bn) return known.b & 1;
  Canon ca(*this), cb(*this);
  ca.normalize(an);
  cb.normalize(bn);
  const bool same = ca.equals(cb);
  known = Answer{an, bn << 1 | (u32)same};
  return same;
}

bool Levels::geq_go(Lv u, Lv w) {
  while (u != w && v[u].kind == L_SUCC && v[w].kind == L_SUCC) u = v[u].a, w = v[w].a;
  if (u == w) return true;
  CHECK_STACK();
  LEnt eu = v[u], ew = v[w];
  auto k = [&]() -> bool {
    if (ew.kind == L_IMAX) return geq_go(u, ew.a) && geq_go(u, ew.b);
    Lv wb = base(w);
    return (base(u) == wb || wb == zero) && offset(u) >= offset(w);
  };
  if (ew.kind == L_ZERO) return true;
  if (ew.kind == L_MAX) return geq_go(u, ew.a) && geq_go(u, ew.b);
  if (eu.kind == L_MAX) return geq_go(eu.a, w) || geq_go(eu.b, w) || k();
  if (eu.kind == L_IMAX) return geq_go(eu.b, w);
  return k();
}

bool Levels::geq(Lv a, Lv b) {
  if (a == b) return true;
  if (geq_go(normalize(a), normalize(b))) return true;
  Canon ca(*this), cb(*this);
  ca.normalize(a);
  cb.normalize(b);
  return cb.le(ca);
}
