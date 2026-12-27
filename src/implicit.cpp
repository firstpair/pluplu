// Lean generates the recursor when it adds an inductive type, even when the
// file omits the recursor. A later declaration may use it. For an ordinary
// block with one type, ask the reference kernel to make the missing record.
// Put that record in the block itself, so order, prelude admission, typing
// and comparison with the generated rules use exactly their usual paths.
#include "order.h"
#include "ref.h"

namespace {
// Permanent storage for the lists that go with the new records.
Arena lists;

// Copy a local recursor out of the reference kernel. Only the spare rows of
// the reader's arrays are written. The counts advance only on success.
struct ExportRec {
  RStore& S;
  Vec<u32> rows, levels;    // local id -> row id plus one
  u32 nnodes, nlevels;

  ExportRec(RStore& s, u32 ne, u32 nl) : S(s), nnodes(ne), nlevels(nl) {
    rows.resize_zero(S.n.n);
    levels.resize_zero(S.lv.v.n);
    levels[S.lv.zero] = 1;
    for (u32 i : S.lv.imp_touched) levels[S.lv.imp[i] - 1] = i + 1;
    // Imported subterms, including literals, already have a permanent home.
    if (S.imp.t) for (u32 i = 0; i <= S.imp.mask; i++) {
      const auto& x = S.imp.t[i];
      if (x.gen == S.imp.gen) rows[x.v] = (u32)x.k + 1;
    }
  }

  u32 level(Lv l) {
    if (levels[l]) return levels[l] - 1;
    CHECK_STACK();
    const LEnt& e = S.lv.v[l];
    u32 a = e.a, b = e.b;
    if (e.kind == L_PARAM) {
      if (a >= G.nnames) decline("fresh parameter name");
    } else {
      a = level(a);
      if (e.kind != L_SUCC) b = level(b);
    }
    if (nlevels == G.level_cap) decline("level table full");
    G.levels[nlevels] = LevelEnt{e.kind, a, b};
    G.level_flags[nlevels] = S.lv.has_param(l);
    levels[l] = nlevels + 1;
    return nlevels++;
  }

  static u64 reads(u32 id) {
    const Row& r = G.nodes[id];
    if (r.hi & HI_MORE) decline("wide recursor");
    return (node_sup(r.w) & (SUP_OVF - 1)) | (u64)r.hi << SUP_BITS;
  }

  u32 row(E e) {
    if (rows[e]) return rows[e] - 1;
    CHECK_STACK();
    const Node& x = S.n[e];
    const u32 t = node_tag(x.w);
    Row r{t | F_READY | (x.w & (F_LPARAM | F_X)), x.a, 0, 0, 0, 0};
    u64 m = 0;
    switch (t) {
      case T_BVAR:
        if (x.a >= SUP_KNOWN) decline("wide recursor");
        m = 1ull << x.a;
        break;
      case T_SORT: r.a = level(x.a); break;
      case T_CONST: {
        if (x.a >= G.nnames) decline("fresh constant name");
        const u32* us = S.const_lvls(e);
        u32* gl = lists.make<u32>(us[0] + 1);
        gl[0] = us[0];
        for (u32 j = 1; j <= gl[0]; j++) gl[j] = level(us[j]);
        r.b = (u32)(uintptr_t)gl;
        r.c = (u32)((u64)(uintptr_t)gl >> 32);
        break;
      }
      case T_APP: case T_LAM: case T_PI:
        r.a = row(x.a);
        r.b = row(x.b);
        m = reads(r.a) | (reads(r.b) >> (t != T_APP));
        break;
      case T_LET:
        r.a = row(x.a);
        r.b = row(x.b);
        r.c = row(x.c);
        m = reads(r.a) | reads(r.b) | (reads(r.c) >> 1);
        break;
      case T_PROJ:
        if (x.a >= G.nnames) decline("fresh projection name");
        r.b = x.b;
        r.c = row(x.c);
        m = reads(r.c);
        break;
      default: decline("unsupported term in a generated recursor");
    }
    if (nnodes == G.node_cap) decline("expression table full");
    r.hi = (u32)(m >> SUP_BITS);
    r.w |= (((u32)m & (SUP_OVF - 1)) | (r.hi ? SUP_OVF : 0)) << SUP_SHIFT;
    const u32 at = row_at(nnodes++);
    G.nodes[at] = r;
    rows[e] = at + 1;
    return at;
  }

  Decl recursor(u32 task, const Decl* d) {
    Decl q = *d;
    q.task = task;
    q.type = row(d->type);
    u32* params = q.nlp ? lists.make<u32>(q.nlp) : nullptr;
    for (u32 i = 0; i < q.nlp; i++) {
      params[i] = d->lps[i];
      if (params[i] >= G.nnames) decline("fresh level name");
    }
    q.lps = params;
    const u32* src = d->ext;
    const u32 rules = 1 + src[0];
    const size_t n = rules + 1 + (size_t)3 * src[rules];
    u32* ext = lists.make<u32>(n);
    memcpy(ext, src, n * 4);
    for (size_t j = rules + 3; j < n; j += 3) ext[j] = row(src[j]);
    q.ext = ext;
    return q;
  }
};
}  // namespace

void supply_recursors(bool quot_init, bool verbose) {
  if (!G.bare_blocks) return;
  struct Missing { u32 task, name; };
  Vec<Missing> missing;
  for (u32 i = 0; i < G.ntasks; i++) {
    const Task& t = G.tasks[i];
    if (t.kind != TK_INDUCT || t.ntypes != 1 || t.nrecs) continue;
    const Decl& d = G.decls[t.first];
    if (d.safety != SAFE || d.n3 || d.ext[0] != 1) continue;
    const u32 name = find_name_str(d.name, (const u8*)"rec", 3);
    if (name != NONE && G.decl_of_name[name] == NONE) missing.push({i, name});
  }
  if (!missing.n || has_cycle()) return;

  // Keep the reader's storage intact. While replaying, append the new
  // declarations at the end so the next block can use them. For example,
  // the type of a constructor of Decidable can need Bool.rec.
  const u32 first = G.ndecls;
  const size_t capacity = (size_t)first + missing.n;
  if (capacity >= NONE) decline("too many declarations");
  const Decl* original = G.decls;
  G.decls = (Decl*)reserve_pages(capacity * sizeof(Decl));
  memcpy(G.decls, original, (size_t)first * sizeof(Decl));

  RK K;
  K.init();
  K.quot_init = quot_init;
  K.format = G.format;
  // Unlike a worker, this kernel can import levels added after it starts.
  release_pages(K.S.lv.imp, ((size_t)G.nlevels + 1) * 4);
  K.S.lv.imp = (u32*)reserve_pages((size_t)G.level_cap * 4);
  for (Missing m : missing) {
    K.fuel = 1000000;
    bool ok = false;
    const char* why = attempt(g_escape, [&] {
      try {
        K.check_task(m.task, 0);
        ok = true;
      } catch (KernelError&) {
      } catch (NeedNames&) {
      } catch (OutOfFuel&) {
      }
    });
    if (why || !ok) continue;
    const Decl* d = K.env->find(m.name);
    if (!d || d->kind != DK_REC) continue;
    ExportRec copy(K.S, G.nnodes, G.nlevels);
    const auto mark = lists.mark();
    if (attempt(g_escape, [&] { G.decls[G.ndecls] = copy.recursor(m.task, d); })) {
      lists.release_to(mark);
      continue;
    }
    G.nnodes = copy.nnodes;
    G.nlevels = copy.nlevels;
    G.decl_of_name[m.name] = G.ndecls++;
  }
  K.S.arena.free_all();
  release_pages(K.S.lv.imp, (size_t)G.level_cap * 4);
  if (G.ndecls == first) return;

  // Put each new record beside its constructors. Even at the last block
  // we cannot reach an appended record before its turn: j <= k throughout.
  u32 j = 0, k = first;
  for (u32 i = 0; i < G.ntasks; i++) {
    Task& t = G.tasks[i];
    u32 n = t.kind == TK_DECL ? 1 : t.ntypes + t.nctors + t.nrecs;
    memcpy(G.decls + j, original + t.first, (size_t)n * sizeof(Decl));
    t.first = j;
    j += n;
    if (k < G.ndecls && G.decls[k].task == i) {
      G.decls[j++] = G.decls[k++];
      t.nrecs++;
    }
  }
  for (u32 i = 0; i < G.ndecls; i++) G.decl_of_name[G.decls[i].name] = i;
  if (verbose) fprintf(stderr, "supplied %u recursors\n", G.ndecls - first);
}
