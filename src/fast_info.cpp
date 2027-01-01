// What a constant's declaration tells about its applications, read off the
// export's rows without any reduction. "Not known" is always a right answer.
//
//  - Whether f a b is a proof. If the type of f ends, after its binders, in
//    something that is a proposition, every application of f is a proof. If it
//    ends in a sort, or in a type that is in a sort other than Prop, none is,
//    also with more arguments than binders or fewer: a function type is a
//    proposition just if its codomain is.
//  - Whether f a b, where that is a type, is a proposition.
//  - Which arguments two applications of f may differ in and still be equal.
//    If f unfolds and the function's body does not mention an argument, that
//    one. And if a binder's type is a proposition, that one, for any two proofs
//    of the same proposition are equal; provided that it is the same one: its
//    type must not mention an argument that nobody has compared.
#include "kernel.h"
#include "wk.h"

namespace {

enum Class { UNKNOWN = 0, PROP, DATA };   // of a type: a proposition; not one

const u32 MAX_BINDERS = 64;

struct Context {
  u32 n = 0;
  u32 ty[MAX_BINDERS];   // the rows of the binders' types, outermost first
};

u32 tag_of(u32 row) { return node_tag(G.nodes[row].w); }

u32 strip(u32 row) {
  while (tag_of(row) == T_MDATA) row = G.nodes[row].a;
  return row;
}

const Decl* safe_decl(u32 name) {
  const u32 di = name < G.nnames ? G.decl_at(name) : NONE;
  if (di == NONE) return nullptr;
  const Decl* d = &G.decls[di];
  return d->safety == SAFE ? d : nullptr;
}

// Is the level zero (PROP) or never zero (DATA)? The parameters of `of` stand
// for the levels in `ls`; any other parameter may be anything.
Class level_class(u32 l, const Decl* of, const u32* ls, int fuel) {
  if (fuel == 0) return UNKNOWN;
  const LevelEnt& e = G.levels[l];
  switch (e.kind) {
    case L_ZERO: return PROP;
    case L_SUCC: return DATA;
    case L_MAX: {
      const Class x = level_class(e.a, of, ls, fuel - 1), y = level_class(e.b, of, ls, fuel - 1);
      if (x == DATA || y == DATA) return DATA;
      return x == PROP && y == PROP ? PROP : UNKNOWN;
    }
    case L_IMAX: return level_class(e.b, of, ls, fuel - 1);
    case L_PARAM:
      if (!of || !ls || ls[0] != of->nlp) return UNKNOWN;
      for (u32 i = 0; i < of->nlp; i++)
        if (of->lps[i] == e.a) return level_class(ls[1 + i], nullptr, nullptr, fuel - 1);
      return UNKNOWN;
    default: return UNKNOWN;
  }
}

// Something of this type, given m arguments: if that is a type, which?
Class former_class(u32 type, u32 m, const Decl* of, const u32* ls) {
  type = strip(type);
  while (m && tag_of(type) == T_PI) {
    type = strip(G.nodes[type].b);
    m--;
  }
  if (m || tag_of(type) != T_SORT) return UNKNOWN;
  return level_class(G.nodes[type].a, of, ls, 16);
}

// Of a type that stands in this context.
Class type_class(u32 row, Context& ctx) {
  const u32 n0 = ctx.n;
  Class r = UNKNOWN;
  for (;;) {
    row = strip(row);
    if (tag_of(row) != T_PI) break;
    if (ctx.n == MAX_BINDERS) {
      ctx.n = n0;
      return UNKNOWN;
    }
    ctx.ty[ctx.n++] = G.nodes[row].a;
    row = G.nodes[row].b;
  }
  if (tag_of(row) == T_SORT) {
    r = DATA;
  } else {
    u32 m = 0;
    while (tag_of(row) == T_APP) {
      row = strip(G.nodes[row].a);
      m++;
    }
    const Row& h = G.nodes[row];
    if (node_tag(h.w) == T_CONST) {
      if (const Decl* d = safe_decl(h.a)) r = former_class(d->type, m, d, const_levels(h));
    } else if (node_tag(h.w) == T_BVAR && h.a < ctx.n) {
      r = former_class(ctx.ty[ctx.n - 1 - h.a], m, nullptr, nullptr);
    } else if (node_tag(h.w) == T_PROJ) {
      // A field that is a type: its own type in the constructor's.
      const Decl* s = safe_decl(h.a);
      if (s && s->kind == DK_INDUCT) {
        const u32* ctors = s->ext + 1 + s->ext[0];
        const Decl* c = ctors[0] == 1 ? safe_decl(ctors[1]) : nullptr;
        if (c && c->kind == DK_CTOR) {
          u32 t = strip(c->type);
          u64 k = (u64)c->n3 + h.b;
          while (k && tag_of(t) == T_PI) {
            t = strip(G.nodes[t].b);
            k--;
          }
          if (!k && tag_of(t) == T_PI) r = former_class(G.nodes[t].a, m, nullptr, nullptr);
        }
      }
    }
  }
  ctx.n = n0;
  return r;
}

// May the row read variable i? "Yes" unless its word shows that it does not.
bool may_read(u32 row, u32 i) {
  const Row& n = G.nodes[row];
  const u32 m = node_sup(n.w);
  if (i < SUP_BITS) return (m >> i) & 1u;
  if (!(m & SUP_OVF)) return false;
  if ((n.hi & HI_MORE) || i >= SUP_KNOWN) return true;
  return (n.hi >> (i - SUP_BITS)) & 1u;
}

}  // namespace

static u64 read_const_info(const Decl* d) {
  u64 r = CI_KNOWN | (may_be_native(d->name) ? CI_NATIVE : 0);
  // The arguments that the body of a definition does not mention.
  u64 unread = 0;
  u32 arity = 0;
  if (d->kind == DK_DEF) {
    u32 body = d->value;
    while (arity < CI_ARGS && tag_of(body) == T_LAM) {
      body = G.nodes[body].b;
      arity++;
    }
    for (u32 i = 0; i < arity; i++)
      if (!may_read(body, arity - 1 - i)) unread |= 1ull << i;
  }
  // Those that are proofs.
  Context ctx;
  u64 proofs = 0;
  u32 t = strip(d->type);
  while (tag_of(t) == T_PI && ctx.n < MAX_BINDERS) {
    const u32 dom = G.nodes[t].a, i = ctx.n;
    if (i < CI_ARGS && !((unread >> i) & 1u) && type_class(dom, ctx) == PROP) {
      bool same = true;
      for (u64 u = unread & ((1ull << i) - 1); u && same; u &= u - 1)
        same = !may_read(dom, i - 1 - (u32)__builtin_ctzll(u));
      if (same) proofs |= 1ull << i;
    }
    ctx.ty[ctx.n++] = dom;
    t = strip(G.nodes[t].b);
  }
  r |= unread | proofs | (u64)arity << CI_ARITY_SHIFT;
  if (tag_of(t) == T_PI) return r;   // more binders than there is room for
  if (tag_of(t) == T_SORT) {
    r |= CI_DATA;
    // Whatever its parameters are: which ones a constant has is not looked at.
    switch (level_class(G.nodes[t].a, nullptr, nullptr, 16)) {
      case PROP: r |= CI_PROP; break;
      case DATA: r |= CI_TYPE; break;
      default: break;
    }
  } else {
    switch (type_class(t, ctx)) {
      case PROP: r |= CI_PROOF; break;
      case DATA: r |= CI_DATA; break;
      default: break;
    }
  }
  return r;
}

// Is it one of the functions that have a native version?
bool may_be_native(u32 name) {
  const u32 fs[] = {WK.Nat_add, WK.Nat_sub, WK.Nat_mul, WK.Nat_pow, WK.Nat_gcd, WK.Nat_mod, WK.Nat_div,
                    WK.Nat_beq, WK.Nat_ble, WK.Nat_land, WK.Nat_lor, WK.Nat_xor, WK.Nat_shiftLeft,
                    WK.Nat_shiftRight, WK.Nat_succ, WK.ByteArray_size, WK.ByteArray_getAsNat};
  for (u32 f : fs)
    if (f == name) return true;
  return false;
}
// Worked out when first asked for and kept for all workers. Two may find it out
// at once: they find the same.
static u64* info_table() {
  static u64* const table = [] {
    // While the file is read nobody knows how many there will be.
    if (G.decl_cap) return (u64*)reserve_pages((size_t)G.decl_cap * 8);
    const size_t bytes = (size_t)(G.ndecls + 1) * 8;
    void* p = reserve_pages(bytes);
    populate_pages(p, bytes);
    return (u64*)p;
  }();
  return table;
}
void forget_const_info(const Decl* d) { info_table()[d - G.decls] = 0; }
void forget_const_infos() { renew_pages(info_table(), (size_t)G.decl_cap * 8); }
void fetch_const_info(u32 decl) { __builtin_prefetch(&info_table()[decl]); }
u64 const_info(const Decl* d) {
  static u64* const table = info_table();
  u64* p = &table[d - G.decls];
  u64 r = __atomic_load_n(p, __ATOMIC_RELAXED);
  if (!r) {
    r = read_const_info(d);
    __atomic_store_n(p, r, __ATOMIC_RELAXED);
  }
  return r;
}

#ifdef PLU_COUNT
u64 proof_binders(const Decl* d) {
  static std::atomic<u64>* const table = (std::atomic<u64>*)calloc((size_t)(G.decl_cap ? G.decl_cap : G.ndecls + 1), 8);
  std::atomic<u64>& e = table[d - G.decls];
  u64 r = e.load(std::memory_order_relaxed);
  if (r) return r;
  r = 1ull << 63;
  Context ctx;
  u32 t = strip(d->type);
  while (tag_of(t) == T_PI && ctx.n < 63) {
    const u32 dom = G.nodes[t].a, i = ctx.n;
    if (type_class(dom, ctx) == PROP) r |= 1ull << i;
    ctx.ty[ctx.n++] = dom;
    t = strip(G.nodes[t].b);
  }
  e.store(r, std::memory_order_relaxed);
  return r;
}
#endif

int row_is_prop(u32 row) {
  Context ctx;
  switch (type_class(row, ctx)) {
    case PROP: return 1;
    case DATA: return 0;
    default: return 2;
  }
}

#ifdef PLU_COUNT
std::atomic<u64> g_by_steps[2][64];
#endif
void FastStats::print() const {
  auto M = [](u64 x) { return (double)x * 1e-6; };
  fprintf(stderr, "  %llu sessions, %llu of open values; %.0f MB of values; %.2fM steps\n", (unsigned long long)resets,
          (unsigned long long)open_resets, M(units * 8), M(steps));
#ifdef PLU_COUNT
  fprintf(stderr, "  %.2fM values (%.2fM open, %.0f bytes each); %.2fM evaluated, %.2fM typed, %.2fM checked, %.2fM found again\n",
          M(values), M(opens), values ? (double)units * 8 / (double)values : 0.0, M(evals), M(types), M(checks), M(hits));
  static const char* const NAMES[PURPOSES] = {"other", "an argument", "its domain", "the result's type", "a binder or statement", "a let",
                                              "inferring only", "a declaration", "a body", "a rule", "a field", "opening", "two sides"};
  for (u32 k = 0; k < PURPOSES; k++)
    fprintf(stderr, "  evaluated for %-22s %8.2fM, applications that gave an old value %8.2fM; in proofs %8.2fM, for %.2fM arguments\n",
            NAMES[k], M(why.evals[k]), M(why.old[k]), M(why.proofs[k]), M(why.args[k]));
  for (u32 k = 0; k < 64; k++)
    if (const u64 n = g_by_steps[0][k])
      fprintf(stderr, "  %llu declarations of %llu steps and more, below twice that: %.3fM steps\n", (unsigned long long)n, 1ull << k, M(g_by_steps[1][k]));
#endif
  fprintf(stderr, "  %.2fM guesses at equal arguments, %.2fM ran out after %.2fM steps; %llu thrown, %llu steps put off\n",
          M(probes), M(probes_out), M(probe_lost), (unsigned long long)thrown, (unsigned long long)waited);
}
