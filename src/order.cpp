// See order.h.
#include "order.h"
#include "prelude.h"
#include "wk.h"
#include <atomic>
#include <initializer_list>
#include <thread>
#include <vector>

const Decl* stored_decl(u32 name) {
  if (name >= G.nnames) return nullptr;
  u32 di = G.decl_of_name[name];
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

// The record of the declaration of this name, plus one; 0 if there is none.
static u32 task_p1(u32 name) {
  if (name >= G.nnames) return 0;
  u32 di = G.decl_of_name[name];
  return di == NONE ? 0 : G.decls[di].task + 1;
}

static u32 max_of(std::initializer_list<u32> xs) {
  u32 m = 0;
  for (u32 x : xs)
    if (x > m) m = x;
  return m;
}

template <class F> static void in_parallel(int threads, u64 n, u64 step, F&& f) {
  std::atomic<u64> next{0};
  auto work = [&]() {
    for (;;) {
      u64 lo = next.fetch_add(step);
      if (lo >= n) break;
      f(lo, lo + step < n ? lo + step : n);
    }
  };
  std::vector<std::thread> ths;
  if (n > step)
    for (int i = 1; i < threads; i++) ths.emplace_back(work);
  work();
  for (auto& th : ths) th.join();
}

bool file_order_is_replayable(int threads) {
  // A literal counts as naming its type and all that the kernel makes of it.
  u32 nat_t = max_of({task_p1(WK.Nat), task_p1(WK.Nat_zero), task_p1(WK.Nat_succ)});
  u32 list_t = max_of({task_p1(WK.List), task_p1(WK.List_cons), task_p1(WK.List_nil)});
  u32 bytes_t = max_of({task_p1(WK.ByteArray), task_p1(WK.Array), task_p1(WK.Array_mk), task_p1(WK.UInt8),
                        task_p1(WK.UInt8_ofNat), list_t, nat_t});
  u32 str_t;
  if (G.format < 32)
    str_t = max_of({task_p1(WK.String), task_p1(WK.String_ofList), task_p1(WK.Char), task_p1(WK.Char_ofNat),
                    list_t, nat_t});
  else
    str_t = max_of({task_p1(WK.String), bytes_t});

  // The reader noted every row that names a constant or is a literal: the
  // name gives way to its declaration's record, plus one.
  in_parallel(threads, G.ncrefs, 1u << 16, [&](u64 lo, u64 hi) {
    for (u64 i = lo; i < hi; i++) {
      u32 nm = (u32)G.crefs[i];
      u32 t;
      if (nm == CREF_NAT) t = nat_t;
      else if (nm == CREF_STR) t = str_t;
      else if (nm == CREF_BYTES) t = bytes_t;
      else t = task_p1(nm);
      G.crefs[i] = (G.crefs[i] & 0xFFFFFFFF00000000ull) | t;
    }
  });

  // Is every block within one record, and alone there? Of two in one record
  // neither would come before the other.
  std::atomic<bool> spread{false};
  in_parallel(threads, G.ntasks, 1u << 12, [&](u64 lo, u64 hi) {
    for (u64 t = lo; t < hi; t++) {
      const Task& T = G.tasks[t];
      if (T.kind != TK_INDUCT) continue;
      u32 n = T.ntypes + T.nctors + T.nrecs, block = NONE;
      for (u32 i = 0; i < n; i++) {
        const Decl* d = &G.decls[T.first + i];
        if (d->safety != SAFE) continue;
        const u32 rep = rep_of(d);
        if (G.decls[rep].task != (u32)t || (block != NONE && rep != block)) spread.store(true, std::memory_order_relaxed);
        block = rep;
      }
    }
  });
  bool ok = !spread.load();

  // Rows only name rows before them, and a record only rows before it. So
  // what a record can reach is named before it in the file; `run` is the
  // furthest record any of that names, plus one.
  u32 eq_t = task_p1(WK.Eq);
  u64 j = 0;
  u32 run = 0;
  for (u32 t = 0; t < G.ntasks; t++) {
    Task& T = G.tasks[t];
    while (j < G.ncrefs && (u32)(G.crefs[j] >> 32) < T.rows_end) {
      u32 x = (u32)G.crefs[j];
      if (x > run) run = x;
      j++;
    }
    if (T.kind == TK_INDUCT) {
      T.careful = 1;
      if (run > t + 1) ok = false;
    } else {
      const Decl& d = G.decls[T.first];
      // The quotient's constants stand on `Eq`, which their types need not name.
      T.careful = run > t || (d.kind == DK_QUOT && eq_t > t) ? 1 : 0;
      if (T.careful && d.safety == SAFE) ok = false;
    }
  }
  G.crefs = nullptr;   // the memory is not the array's own: see Spare in reader.cpp
  G.ncrefs = 0;
  return ok;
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
