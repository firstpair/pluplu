// See order.h.
#include "order.h"
#include "prelude.h"
#include "wk.h"
#include <initializer_list>

const Decl* stored_decl(u32 name) {
  if (name >= G.nnames) return nullptr;
  u32 di = G.decl_at(name);
  if (di == NONE) return nullptr;
  const Decl* d = &G.decls[di];
  return d->safety == SAFE ? d : nullptr;
}

u32 rep_of(const Decl* d) {
  for (int hops = 0; hops < 3; hops++) {
    if (d->kind == DK_INDUCT) {
      if (d->ext[0] == 0) break;
      const Decl* f = stored_decl(d->ext[1]);
      if (f && f->kind == DK_INDUCT) return (u32)(f - G.decls);
      break;
    }
    if (d->kind == DK_CTOR) {
      const Decl* i = stored_decl(d->n1);
      if (!i || i->kind != DK_INDUCT) break;
      d = i;
      continue;
    }
    if (d->kind == DK_REC) {
      if (d->name == 0 || d->name >= G.nnames) break;
      const Decl* i = stored_decl(G.names[d->name].pre);
      if (!i || i->kind != DK_INDUCT) break;
      d = i;
      continue;
    }
    break;
  }
  return (u32)(d - G.decls);
}

// ---------------------------------------------------------------------------
// The order of the file.

// The declaration of this name, plus one; 0 if there is none.
static u32 decl_p1(u32 name) { return name < G.nnames ? G.decl_of_name[name] + 1 : 0; }
static_assert(NONE + 1 == 0);

static u32 max_of(std::initializer_list<u32> xs) {
  u32 m = 0;
  for (u32 x : xs)
    if (x > m) m = x;
  return m;
}

static FORCE_INLINE u32 decls_in(const Task& T) { return T.kind == TK_INDUCT ? T.ntypes + T.nctors + T.nrecs : 1; }

// The declarations stand in the order of their records. So a record comes after
// all that it names if the last declaration that is named there stands before its
// own ones.
bool file_order_is_replayable(int threads) {
  // A literal counts as naming its type and all that the kernel makes of it.
  const u32 nat = max_of({decl_p1(WK.Nat), decl_p1(WK.Nat_zero), decl_p1(WK.Nat_succ)});
  const u32 list = max_of({decl_p1(WK.List), decl_p1(WK.List_cons), decl_p1(WK.List_nil)});
  const u32 bytes = max_of({decl_p1(WK.ByteArray), decl_p1(WK.Array), decl_p1(WK.Array_mk), decl_p1(WK.UInt8),
                            decl_p1(WK.UInt8_ofNat), list, nat});
  const u32 str = G.format < 32 ? max_of({decl_p1(WK.String), decl_p1(WK.String_ofList), decl_p1(WK.Char),
                                          decl_p1(WK.Char_ofNat), list, nat})
                                : max_of({decl_p1(WK.String), bytes});

  // The reader noted every row that names a constant or is a literal: the
  // name gives way to its declaration, plus one. Of each piece of the list the
  // last such declaration is wanted below.
  const u64 PIECE = 1u << 16;
  std::vector<u32> furthest((size_t)(G.ncrefs / PIECE) + 2);   // in the pieces before this one
  in_parallel(threads, G.ncrefs, PIECE, [&](u64 lo, u64 hi) {
    u32 run = 0;
    for (u64 i = lo; i < hi; i++) {
      const u32 name = (u32)G.crefs[i];
      const u32 d = name == CREF_NAT ? nat : name == CREF_STR ? str : name == CREF_BYTES ? bytes : decl_p1(name);
      G.crefs[i] = (G.crefs[i] & 0xFFFFFFFF00000000ull) | d;
      if (d > run) run = d;
    }
    furthest[(size_t)(lo / PIECE) + 1] = run;
  });
  for (size_t i = 1; i < furthest.size(); i++)
    if (furthest[i] < furthest[i - 1]) furthest[i] = furthest[i - 1];

  // Rows only name rows before them, and a record only rows before it. So
  // what a record can reach is named before it in the file; `run` is the last
  // declaration that any of that names, plus one.
  const u32 eq = decl_p1(WK.Eq);
  std::atomic<bool> in_order{true};
  in_parallel(threads, G.ntasks, 1u << 12, [&](u64 lo, u64 hi) {
    // Where the rows of the first of these records begin.
    const u32 row = lo ? G.tasks[lo - 1].rows_end : 0;
    u64 j = 0;
    for (u64 n = G.ncrefs; n;) {
      const u64 half = n / 2;
      if ((u32)(G.crefs[j + half] >> 32) < row) j += half + 1, n -= half + 1;
      else n = half;
    }
    u32 run = furthest[(size_t)(j / PIECE)];
    for (u64 i = j / PIECE * PIECE; i < j; i++)
      if ((u32)G.crefs[i] > run) run = (u32)G.crefs[i];
    bool ok = true;
    for (u32 t = (u32)lo; t < (u32)hi; t++) {
      Task& T = G.tasks[t];
      for (; j < G.ncrefs && (u32)(G.crefs[j] >> 32) < T.rows_end; j++)
        if ((u32)G.crefs[j] > run) run = (u32)G.crefs[j];
      if (T.kind == TK_INDUCT) {
        T.careful = 1;
        const u32 n = decls_in(T);
        if (run > T.first + n) ok = false;
        // Is every block within one record, and alone there? Of two in one
        // record neither would come before the other.
        u32 block = NONE;
        for (u32 i = T.first; i < T.first + n; i++) {
          const Decl* d = &G.decls[i];
          if (d->safety != SAFE) continue;
          const u32 rep = rep_of(d);
          if (rep - T.first >= n || (block != NONE && rep != block)) ok = false;
          block = rep;
        }
      } else {
        const Decl& d = G.decls[T.first];
        // The quotient's constants stand on `Eq`, which their types need not name.
        T.careful = run > T.first || (d.kind == DK_QUOT && eq > T.first) ? 1 : 0;
        if (T.careful && d.safety == SAFE) ok = false;
      }
    }
    if (!ok) in_order.store(false, std::memory_order_relaxed);
  });
#ifdef PLU_DEBUG
  // The same, one after the other, and by records.
  {
    const auto record_p1 = [](u32 d) { return d ? G.decls[d - 1].task + 1 : 0; };
    u64 j = 0;
    u32 run = 0;
    bool ok = true;
    for (u64 i = 1; i < G.ncrefs; i++) CHECK(G.crefs[i - 1] >> 32 < G.crefs[i] >> 32);
    for (u32 t = 0; t < G.ntasks; t++) {
      const Task& T = G.tasks[t];
      CHECK(!t || G.tasks[t - 1].rows_end <= T.rows_end);
      CHECK(T.first == (t ? G.tasks[t - 1].first + decls_in(G.tasks[t - 1]) : 0));
      for (; j < G.ncrefs && (u32)(G.crefs[j] >> 32) < T.rows_end; j++) run = max_of({run, record_p1((u32)G.crefs[j])});
      u32 block = NONE;
      for (u32 i = 0; i < decls_in(T); i++) {
        const Decl* d = &G.decls[T.first + i];
        CHECK(d->task == t);
        if (d->safety != SAFE) continue;
        if (T.kind != TK_INDUCT) {
          const bool far = run > t || (d->kind == DK_QUOT && record_p1(eq) > t);
          CHECK(T.careful == far);
          if (far) ok = false;
          continue;
        }
        const u32 rep = rep_of(d);
        if (G.decls[rep].task != t || (block != NONE && rep != block)) ok = false;
        block = rep;
      }
      if (T.kind == TK_INDUCT && run > t + 1) ok = false;
    }
    CHECK(ok == in_order.load());
  }
#endif
  G.crefs = nullptr;   // the memory is not the array's own: see Spare in reader.cpp
  G.ncrefs = 0;
  return in_order.load();
}

// ---------------------------------------------------------------------------
// The search.

namespace {

struct DepGraph {
  GenMap seen;
  Vec<u32> work;
  Vec<u32> pool;      // edge targets of the nodes on the path
  Vec<u8> color;      // 0 new, 1 on the path, 2 done
  struct Frame { u32 node, begin, end, pos; };
  Vec<Frame> path;
  bool self_loop = false;

  // An edge from the node `self` to the declaration of this name.
  void edge(u32 name, u32 self, bool block) {
    const Decl* d = stored_decl(name);
    if (!d) return;
    u32 r = rep_of(d);
    if (r == self) {
      // A block names its own types and constructors; anything else that
      // leads back to the node is a circle.
      if (block && (d->kind == DK_INDUCT || d->kind == DK_CTOR)) return;
      self_loop = true;
      return;
    }
    pool.push(r);
  }

  void consts(u32 root, u32 self, bool block) {
    work.clear();
    work.push(root);
    while (work.n) {
      u32 e = work.pop();
      bool was;
      u32* s = seen.slot(e, &was);
      if (was) continue;
      *s = 1;
      const Node& x = G.nodes[e];
      switch (node_tag(x.w)) {
        case T_CONST: edge(x.a, self, block); break;
        // A literal stands on its type and on what the kernels look up when
        // they type it (infer_lit).
        case T_NAT: edge(WK.Nat, self, block); break;
        case T_STR:
          edge(WK.String, self, block);
          if (P.str_by_oflist) {
            edge(WK.String_ofList, self, block);
            edge(WK.Char_ofNat, self, block);
            edge(WK.List_cons, self, block);
            edge(WK.List_nil, self, block);
            edge(WK.Nat, self, block);
          }
          break;
        case T_BYTES: edge(WK.ByteArray, self, block); break;
        case T_APP: case T_LAM: case T_PI: work.push(x.a); work.push(x.b); break;
        case T_LET: work.push(x.a); work.push(x.b); work.push(x.c); break;
        case T_PROJ: work.push(x.c); break;
        case T_MDATA: work.push(x.a); break;
        default: break;
      }
    }
  }

  // Push what the node depends on.
  void deps(u32 node) {
    const Decl* d = &G.decls[node];
    seen.clear();
    if (d->kind == DK_INDUCT) {
      const u32* all = d->ext;
      for (u32 i = 0; i < all[0]; i++) {
        const Decl* m = stored_decl(all[1 + i]);
        if (!m || m->kind != DK_INDUCT) continue;
        consts(m->type, node, true);
        const u32* ctors = m->ext + 1 + m->ext[0];
        for (u32 j = 0; j < ctors[0]; j++) {
          const Decl* c = stored_decl(ctors[1 + j]);
          if (c && c->kind == DK_CTOR) consts(c->type, node, true);
        }
      }
    } else if (d->kind == DK_QUOT) {
      edge(WK.Eq, node, false);
    } else if (d->kind != DK_CTOR && d->kind != DK_REC) {
      consts(d->type, node, false);
      if (d->value != NONE) consts(d->value, node, false);
    }
  }

  void open(u32 node) {
    color[node] = 1;
    Frame f;
    f.node = node;
    f.begin = pool.n;
    deps(node);
    f.end = pool.n;
    f.pos = f.begin;
    path.push(f);
  }

  bool cyclic() {
    color.resize_zero(G.ndecls);
    for (u32 i = 0; i < G.ndecls; i++) {
      const Decl* d = &G.decls[i];
      if (d->safety != SAFE) continue;
      u32 r = rep_of(d);
      if (color[r]) continue;
      open(r);
      while (path.n) {
        if (self_loop) return true;
        Frame& f = path.back();
        if (f.pos < f.end) {
          u32 t = pool[f.pos++];
          if (color[t] == 1) return true;
          if (color[t] == 0) open(t);
        } else {
          color[f.node] = 2;
          pool.n = f.begin;
          path.pop();
        }
      }
    }
    return false;
  }
};

}  // namespace

// Do all types of a block list the same types? If not, "the node of a block"
// means nothing. Every type is looked at, so one step from each will do.
static bool blocks_agree() {
  for (u32 i = 0; i < G.ndecls; i++) {
    const Decl* d = &G.decls[i];
    if (d->kind != DK_INDUCT || d->safety != SAFE) continue;
    for (u32 j = 0; j < d->ext[0]; j++) {
      const Decl* m = stored_decl(d->ext[1 + j]);
      if (!m || m->kind != DK_INDUCT) continue;
      if (m->ext[0] != d->ext[0] || memcmp(m->ext, d->ext, (size_t)(1 + d->ext[0]) * 4) != 0) return false;
    }
  }
  return true;
}

bool quot_comes_out() {
  if (G.format >= 32) return true;
  const auto said = [](u32 name) -> const Decl* {
    const u32 di = name < G.nnames ? G.decl_of_name[name] : NONE;
    return di == NONE ? nullptr : &G.decls[di];
  };
  const Decl* const all[4] = {said(WK.Quot), said(WK.Quot_mk), said(WK.Quot_lift), said(WK.Quot_ind)};
  if (all[0] && all[0]->safety != SAFE) return false;
  bool bare = false;
  for (u32 i = 1; i < 4; i++) {
    if (!all[i]) continue;
    if (all[i]->kind != DK_QUOT) return false;
    bare |= !all[0] || all[0]->kind != DK_QUOT;
  }
  if (!bare) return true;
  // A quotient constant of any other name makes the four as well. That
  // file is not accepted anyway: see RK::check_quot.
  for (u32 i = 0; i < G.ndecls; i++) {
    const Decl* d = &G.decls[i];
    if (d->kind == DK_QUOT && d != all[1] && d != all[2] && d != all[3]) return true;
  }
  return false;
}

bool has_cycle() {
  if (G.format < 32 && !blocks_agree())
    decline("the types of a block do not list the same types; Lean 4.37 might not mind");
  DepGraph g;
  return g.cyclic();
}

void record_deps(u32 task, Vec<u32>& reps) {
  DepGraph g;
  const Task& T = G.tasks[task];
  u32 n = T.kind == TK_INDUCT ? T.ntypes + T.nctors + T.nrecs : 1;
  u32 last = NONE;
  for (u32 i = 0; i < n; i++) {
    const Decl* d = &G.decls[T.first + i];
    if (d->safety != SAFE) continue;
    u32 r = rep_of(d);
    if (r == last) continue;
    last = r;
    g.deps(r);
  }
  for (u32 i = 0; i < g.pool.n; i++) reps.push(g.pool[i]);
}
