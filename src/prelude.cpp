// See prelude.h.
#include "prelude.h"
#include "ref.h"
#include "sha256.h"
#include "wk.h"
#include <algorithm>
#include <stdlib.h>
#include <string.h>

Prelude P;

static const Decl* safe_decl(u32 name) {
  if (name == NONE || name >= G.nnames) return nullptr;
  u32 di = G.decl_at(name);
  if (di == NONE) return nullptr;
  const Decl* d = &G.decls[di];
  return d->safety == SAFE ? d : nullptr;
}

// ---------------------------------------------------------------------------
// Shapes of declarations, read off the export's own rows.

static u32 strip(u32 e) {
  while (node_tag(G.nodes[e].w) == T_MDATA) e = G.nodes[e].a;
  return e;
}

// The value of a level without parameters.
static bool level_value(u32 l, u64* out, int depth = 0) {
  if (depth > 64 || l >= G.nlevels) return false;
  const LevelEnt& x = G.levels[l];
  u64 a, b;
  switch (x.kind) {
    case L_ZERO: *out = 0; return true;
    case L_SUCC:
      if (!level_value(x.a, &a, depth + 1)) return false;
      *out = a + 1;
      return true;
    case L_MAX:
      if (!level_value(x.a, &a, depth + 1) || !level_value(x.b, &b, depth + 1)) return false;
      *out = a > b ? a : b;
      return true;
    case L_IMAX:
      if (!level_value(x.a, &a, depth + 1) || !level_value(x.b, &b, depth + 1)) return false;
      *out = b == 0 ? 0 : (a > b ? a : b);
      return true;
    default: return false;
  }
}

static bool level_is_param(u32 l, u32 p) {
  return l < G.nlevels && G.levels[l].kind == L_PARAM && G.levels[l].a == p;
}

static bool level_is_param_succ(u32 l, u32 p) {
  return l < G.nlevels && G.levels[l].kind == L_SUCC && level_is_param(G.levels[l].a, p);
}

// e is the constant `name` without universe levels.
static bool g_const0(u32 e, u32 name) {
  const Node& x = G.nodes[strip(e)];
  return node_tag(x.w) == T_CONST && x.a == name && const_levels(x)[0] == 0;
}

// e is `name.{l}` with l of value `v`.
static bool g_const_closed(u32 e, u32 name, u64 v) {
  const Node& x = G.nodes[strip(e)];
  if (node_tag(x.w) != T_CONST || x.a != name) return false;
  const u32* ls = const_levels(x);
  u64 got;
  return ls[0] == 1 && level_value(ls[1], &got) && got == v;
}

// e is `name.{p}` for the universe parameter p.
static bool g_const_param(u32 e, u32 name, u32 p) {
  const Node& x = G.nodes[strip(e)];
  if (node_tag(x.w) != T_CONST || x.a != name) return false;
  const u32* ls = const_levels(x);
  return ls[0] == 1 && level_is_param(ls[1], p);
}

static bool g_pi(u32 e, u32* dom, u32* body) {
  const Node& x = G.nodes[strip(e)];
  if (node_tag(x.w) != T_PI) return false;
  *dom = x.a;
  *body = x.b;
  return true;
}

static bool g_app(u32 e, u32* fn, u32* arg) {
  const Node& x = G.nodes[strip(e)];
  if (node_tag(x.w) != T_APP) return false;
  *fn = x.a;
  *arg = x.b;
  return true;
}

static bool g_bvar(u32 e, u32 idx) {
  const Node& x = G.nodes[strip(e)];
  return node_tag(x.w) == T_BVAR && x.a == idx;
}

static bool g_sort_closed(u32 e, u64 v) {
  const Node& x = G.nodes[strip(e)];
  u64 got;
  return node_tag(x.w) == T_SORT && level_value(x.a, &got) && got == v;
}

// e is `Sort (p + 1)`.
static bool g_type_of_param(u32 e, u32 p) {
  const Node& x = G.nodes[strip(e)];
  return node_tag(x.w) == T_SORT && level_is_param_succ(x.a, p);
}

// The constructor `name`: number `cidx` of the inductive type `induct`.
static const Decl* ctor_decl(u32 name, u32 induct, u32 cidx, u32 nparams, u32 nfields, u32 nlp) {
  const Decl* c = safe_decl(name);
  if (!c || c->kind != DK_CTOR || c->n1 != induct || c->n2 != cidx || c->n3 != nparams || c->n4 != nfields) return nullptr;
  if (c->nlp != nlp) return nullptr;
  return c;
}

// The inductive type `name`, alone in its block, with these constructors.
static const Decl* induct_decl(u32 name, u32 nlp, u32 nparams, const u32* ctors, u32 nctors) {
  const Decl* d = safe_decl(name);
  if (!d || d->kind != DK_INDUCT || d->nlp != nlp || d->n1 != nparams || d->n2 != 0) return nullptr;
  const u32* all = d->ext;
  if (all[0] != 1 || all[1] != name) return nullptr;
  const u32* cs = all + 1 + all[0];
  if (cs[0] != nctors) return nullptr;
  for (u32 i = 0; i < nctors; i++)
    if (cs[1 + i] != ctors[i]) return nullptr;
  return d;
}

// inductive Nat : Type | zero : Nat | succ (n : Nat) : Nat
static bool nat_shape() {
  u32 ctors[2] = {WK.Nat_zero, WK.Nat_succ};
  const Decl* n = induct_decl(WK.Nat, 0, 0, ctors, 2);
  if (!n || !g_sort_closed(n->type, 1)) return false;
  const Decl* z = ctor_decl(WK.Nat_zero, WK.Nat, 0, 0, 0, 0);
  if (!z || !g_const0(z->type, WK.Nat)) return false;
  const Decl* s = ctor_decl(WK.Nat_succ, WK.Nat, 1, 0, 1, 0);
  u32 dom, body;
  if (!s || !g_pi(s->type, &dom, &body) || !g_const0(dom, WK.Nat) || !g_const0(body, WK.Nat)) return false;
  return true;
}

// The declared type of `name` is `A → B → C`, or `A → C` when b is NONE.
static const Decl* fn_decl(u32 name, u32 a, u32 b, u32 c) {
  const Decl* d = safe_decl(name);
  if (!d || d->nlp != 0) return nullptr;
  u32 dom, body;
  if (!g_pi(d->type, &dom, &body) || !g_const0(dom, a)) return nullptr;
  if (b != NONE) {
    u32 dom2, body2;
    if (!g_pi(body, &dom2, &body2) || !g_const0(dom2, b)) return nullptr;
    body = body2;
  }
  return g_const0(body, c) ? d : nullptr;
}

// inductive List.{u} (α : Type u) : Type u | nil : List α | cons (head : α) (tail : List α) : List α
static bool list_shape() {
  u32 ctors[2] = {WK.List_nil, WK.List_cons};
  const Decl* l = induct_decl(WK.List, 1, 1, ctors, 2);
  if (!l) return false;
  u32 u = l->lps[0];
  u32 dom, body;
  if (!g_pi(l->type, &dom, &body) || !g_type_of_param(dom, u) || !g_type_of_param(body, u)) return false;
  // `List.{u} α` with α the bound variable `idx`
  auto list_of = [&](u32 e, u32 p, u32 idx) {
    u32 fn, arg;
    return g_app(e, &fn, &arg) && g_const_param(fn, WK.List, p) && g_bvar(arg, idx);
  };
  const Decl* nil = ctor_decl(WK.List_nil, WK.List, 0, 1, 0, 1);
  if (!nil) return false;
  if (!g_pi(nil->type, &dom, &body) || !g_type_of_param(dom, nil->lps[0]) || !list_of(body, nil->lps[0], 0)) return false;
  const Decl* cons = ctor_decl(WK.List_cons, WK.List, 1, 1, 2, 1);
  if (!cons) return false;
  u32 p = cons->lps[0];
  u32 d1, b1, d2, b2;
  if (!g_pi(cons->type, &dom, &body) || !g_type_of_param(dom, p)) return false;
  if (!g_pi(body, &d1, &b1) || !g_bvar(d1, 0)) return false;
  if (!g_pi(b1, &d2, &b2) || !list_of(d2, p, 1) || !list_of(b2, p, 2)) return false;
  return true;
}

// Format 3.1: `String.ofList [Char.ofNat c₁, ..]` is a well-typed term of type
// `String` for any code points, so a string literal can stand for it.
static bool oflist_shape() {
  if (!P.nat_ok || !list_shape()) return false;
  const Decl* ch = safe_decl(WK.Char);
  if (!ch || ch->nlp != 0 || !g_sort_closed(ch->type, 1)) return false;
  const Decl* st = safe_decl(WK.String);
  if (!st || st->nlp != 0 || !g_sort_closed(st->type, 1)) return false;
  if (!fn_decl(WK.Char_ofNat, WK.Nat, NONE, WK.Char)) return false;
  const Decl* of = safe_decl(WK.String_ofList);
  if (!of || of->nlp != 0) return false;
  u32 dom, body, fn, arg;
  if (!g_pi(of->type, &dom, &body) || !g_const0(body, WK.String)) return false;
  if (!g_app(dom, &fn, &arg) || !g_const_closed(fn, WK.List, 0) || !g_const0(arg, WK.Char)) return false;
  return true;
}

// `String` is a one-constructor type whose first field is a `ByteArray`: the
// shape the kernel's rules for string literals are written for.
static bool string_shape() {
  const Decl* s = safe_decl(WK.String);
  if (!s || s->kind != DK_INDUCT || s->nlp != 0 || s->n1 != 0 || s->n2 != 0) return false;
  if (!g_sort_closed(s->type, 1)) return false;
  const u32* all = s->ext;
  if (all[0] != 1 || all[1] != WK.String) return false;
  const u32* cs = all + 1 + all[0];
  if (cs[0] != 1) return false;
  const Decl* c = safe_decl(cs[1]);
  if (!c || c->kind != DK_CTOR || c->n1 != WK.String || c->nlp != 0 || c->n3 != 0 || c->n4 != 2) return false;
  u32 dom, body;
  return g_pi(c->type, &dom, &body) && g_const0(dom, WK.ByteArray);
}

// `ByteArray` is a one-constructor type with one field.
static bool bytes_shape() {
  const Decl* s = safe_decl(WK.ByteArray);
  if (!s || s->kind != DK_INDUCT || s->nlp != 0 || s->n1 != 0 || s->n2 != 0) return false;
  if (!g_sort_closed(s->type, 1)) return false;
  const u32* all = s->ext;
  if (all[0] != 1 || all[1] != WK.ByteArray) return false;
  const u32* cs = all + 1 + all[0];
  if (cs[0] != 1) return false;
  const Decl* c = safe_decl(cs[1]);
  return c && c->kind == DK_CTOR && c->n1 == WK.ByteArray && c->nlp == 0 && c->n3 == 0 && c->n4 == 1;
}

// ---------------------------------------------------------------------------
// Fingerprints.
//
// The fingerprint of a constant covers the constant and everything its
// meaning depends on: its type, its value unless it is a theorem (whose proof
// cannot matter), and the same for every constant mentioned there. Binder
// names and annotations are left out. Two exports give the same fingerprint
// for `Nat.div` exactly when they define the same function with the same
// helpers under the same names.
//
// The digests of names, levels, terms and constants do not depend on whose
// fingerprint they are for. So they are kept: the definitions looked at here
// have most of what they depend on in common.

struct D16 {
  u8 b[16];
  bool odd = false;   // something in it that a release's prelude never has
};

struct Fingerprints {
  GenMap ememo, lmemo, nmemo;         // id -> index into digs, plus 1
  Vec<D16> digs;
  struct Const {
    D16 name;
    u8 local[32];
    bool odd;
    u32 from, n;                      // in mentions
  };
  GenMap cmemo;                       // name -> index into consts, plus 1
  Vec<Const> consts;
  Vec<u32> mentions;                  // the constants each one needs, by name
  // while a constant is looked at
  GenMap met, walked;                 // constants and terms
  struct Frame { u32 e; u32 phase; };
  Vec<Frame> work;
  // while a closure is
  GenMap seen;
  Vec<u32> todo, closure;             // names; indices into consts

  ~Fingerprints() {
    digs.release();
    consts.release();
    mentions.release();
    work.release();
    todo.release();
    closure.release();
  }

  static D16 cut(Sha256& s, bool odd) {
    u8 full[32];
    s.finish(full);
    D16 d;
    memcpy(d.b, full, 16);
    d.odd = odd;
    return d;
  }
  D16 keep(GenMap& memo, u32 id, D16 d) {
    digs.push(d);
    memo.put(id, digs.n);
    return d;
  }

  D16 name_dig(u32 name) {
    if (u32* m = nmemo.find(name)) return digs[*m - 1];
    Sha256 s;
    s.add_u8(0x20);
    // components from the root down
    Vec<u32> chain;
    for (u32 n = name; n != 0 && n < G.nnames && chain.n < 4096; n = G.names[n].pre) chain.push(n);
    for (u32 i = chain.n; i-- > 0;) {
      const NameEnt& x = G.names[chain[i]];
      u32 k = name_kind(x);
      s.add_u8((u8)k);
      if (k == NK_NUM) {
        s.add_u64(x.num);
      } else {
        s.add_u32(name_len(x));
        s.add(x.str, name_len(x));
      }
    }
    const bool odd = chain.n >= 4096;
    chain.release();
    return keep(nmemo, name, cut(s, odd));
  }

  D16 level_dig(u32 l, int depth = 0) {
    if (u32* m = lmemo.find(l)) return digs[*m - 1];
    Sha256 s;
    bool odd = false;
    if (depth > 512 || l >= G.nlevels) {
      odd = true;
      s.add_u8(0x1F);
    } else {
      const LevelEnt& x = G.levels[l];
      switch (x.kind) {
        case L_ZERO: s.add_u8(0x10); break;
        case L_SUCC: {
          D16 a = level_dig(x.a, depth + 1);
          s.add_u8(0x11);
          s.add(a.b, 16);
          odd = a.odd;
          break;
        }
        case L_MAX: case L_IMAX: {
          // Hash the level's meaning, not its spelling: max commutes, and
          // imax(a, succ b) is max(a, succ b) because succ b is never zero.
          // Without this, a semantically identical rewrite of one level in
          // a dependency closure breaks every pin that covers it.
          bool imax = x.kind == L_IMAX;
          if (imax && x.b < G.nlevels && G.levels[x.b].kind == L_SUCC) imax = false;
          D16 a = level_dig(x.a, depth + 1);
          D16 b = level_dig(x.b, depth + 1);
          if (!imax && memcmp(a.b, b.b, 16) > 0) std::swap(a, b);
          s.add_u8(imax ? 0x13 : 0x12);
          s.add(a.b, 16);
          s.add(b.b, 16);
          odd = a.odd || b.odd;
          break;
        }
        default: {
          D16 a = name_dig(x.a);
          s.add_u8(0x14);
          s.add(a.b, 16);
          odd = a.odd;
          break;
        }
      }
    }
    return keep(lmemo, l, cut(s, odd));
  }

  // The constant being looked at needs this one.
  void want(u32 name) {
    bool was;
    u32* slot = met.slot(name, &was);
    if (was) return;
    *slot = 1;
    mentions.push(name);
  }

  D16 memo(u32 e) { return digs[*ememo.find(e) - 1]; }

  // The digest of a term, children first, without recursion. Terms that have
  // one are gone through all the same, once for each constant: what they
  // mention is wanted.
  D16 expr_dig(u32 root) {
    work.clear();
    work.push({root, 0});
    while (work.n) {
      Frame f = work.back();
      u32 e = f.e;
      const Node x = G.nodes[e];
      u32 t = node_tag(x.w);
      u32 kids[3];
      u32 nk = 0;
      switch (t) {
        case T_APP: case T_LAM: case T_PI: kids[0] = x.a; kids[1] = x.b; nk = 2; break;
        case T_LET: kids[0] = x.a; kids[1] = x.b; kids[2] = x.c; nk = 3; break;
        case T_PROJ: kids[0] = x.c; nk = 1; break;
        case T_MDATA: kids[0] = x.a; nk = 1; break;
        default: break;
      }
      if (f.phase == 0) {
        bool was;
        u32* slot = walked.slot(e, &was);
        if (was) {
          work.pop();
          continue;
        }
        *slot = 1;
        switch (t) {
          case T_CONST: case T_PROJ: want(x.a); break;
          case T_NAT: want(WK.Nat); break;
          default: break;
        }
        if (nk) {
          work.back().phase = 1;
          for (u32 i = 0; i < nk; i++) work.push({kids[i], 0});
          continue;
        }
      }
      work.pop();
      if (ememo.has(e)) continue;
      if (t == T_MDATA) {
        keep(ememo, e, memo(kids[0]));
        continue;
      }
      Sha256 s;
      s.add_u8((u8)(1 + t));
      bool odd = false;
      auto add = [&](const D16& d) {
        s.add(d.b, 16);
        odd |= d.odd;
      };
      switch (t) {
        case T_BVAR: s.add_u32(x.a); break;
        case T_SORT: add(level_dig(x.a)); break;
        case T_CONST: {
          add(name_dig(x.a));
          const u32* ls = const_levels(x);
          s.add_u32(ls[0]);
          for (u32 i = 0; i < ls[0]; i++) add(level_dig(ls[1 + i]));
          break;
        }
        case T_PROJ:
          add(name_dig(x.a));
          s.add_u32(x.b);
          add(memo(kids[0]));
          break;
        case T_NAT:
          if (x.w & F_X) {
            const BN* b = (const BN*)node_ptr(x);
            s.add_u32(b->n);
            for (u32 i = 0; i < b->n; i++) s.add_u64(b->d[i]);
          } else {
            u64 v = node_u64(x);
            s.add_u32(v ? 1 : 0);
            if (v) s.add_u64(v);
          }
          break;
        case T_STR: case T_BYTES:
          // No release has a string in the definitions looked at here, and
          // a string's own meaning rests on some of them.
          odd = true;
          break;
        default:
          for (u32 i = 0; i < nk; i++) add(memo(kids[i]));
          break;
      }
      keep(ememo, e, cut(s, odd));
    }
    return memo(root);
  }

  // The constant of this name, as an index into consts.
  u32 constant(u32 name) {
    if (u32* m = cmemo.find(name)) return *m - 1;
    met.clear();
    walked.clear();
    Const c;
    c.name = name_dig(name);
    c.from = mentions.n;
    Sha256 s;
    bool odd = c.name.odd;
    auto add = [&](const D16& d) {
      s.add(d.b, 16);
      odd |= d.odd;
    };
    const Decl* d = safe_decl(name);
    if (!d) {
      // An unsafe or missing constant: nothing a release's closure has.
      odd = true;
      s.add_u8(0xFF);
    } else {
      s.add_u8((u8)(0x40 + d->kind));
      s.add_u32(d->nlp);
      for (u32 i = 0; i < d->nlp; i++) add(name_dig(d->lps[i]));
      add(expr_dig(d->type));
      switch (d->kind) {
        case DK_DEF: case DK_OPAQUE: add(expr_dig(d->value)); break;
        case DK_THM: case DK_AXIOM: break;
        case DK_QUOT:
          s.add_u32(d->n1);
          want(WK.Eq);
          break;
        case DK_INDUCT: {
          s.add_u32(d->n1);
          s.add_u32(d->n2);
          const u32* all = d->ext;
          s.add_u32(all[0]);
          for (u32 i = 0; i < all[0]; i++) {
            add(name_dig(all[1 + i]));
            want(all[1 + i]);
          }
          const u32* cs = all + 1 + all[0];
          s.add_u32(cs[0]);
          for (u32 i = 0; i < cs[0]; i++) {
            add(name_dig(cs[1 + i]));
            want(cs[1 + i]);
          }
          break;
        }
        case DK_CTOR:
          add(name_dig(d->n1));
          s.add_u32(d->n2);
          s.add_u32(d->n3);
          s.add_u32(d->n4);
          want(d->n1);
          break;
        default: {   // DK_REC: made by the kernel from its types
          s.add_u32(d->n1);
          s.add_u32(d->n2);
          s.add_u32(d->n3);
          s.add_u32(d->n4);
          const u32* all = d->ext;
          for (u32 i = 0; i < all[0]; i++) want(all[1 + i]);
          const u32* rules = all + 1 + all[0];
          s.add_u32(rules[0]);
          for (u32 i = 0; i < rules[0]; i++) {
            add(name_dig(rules[1 + 3 * i]));
            s.add_u32(rules[2 + 3 * i]);
            add(expr_dig(rules[3 + 3 * i]));
          }
          break;
        }
      }
    }
    s.finish(c.local);
    c.odd = odd;
    c.n = mentions.n - c.from;
    consts.push(c);
    cmemo.put(name, consts.n);
    return consts.n - 1;
  }

  // The fingerprint of `root`; false when it has none.
  bool run(u32 root, u8 out[32], u32* nconsts = nullptr) {
    if (nconsts) *nconsts = 0;
    if (!safe_decl(root)) return false;
    seen.clear();
    todo.clear();
    closure.clear();
    seen.put(root, 1);
    todo.push(root);
    while (todo.n) {
      if (closure.n > 20000) return false;   // far beyond any prelude closure
      const u32 i = constant(todo.pop());
      if (consts[i].odd) return false;
      closure.push(i);
      for (u32 k = 0; k < consts[i].n; k++) {
        const u32 name = mentions[consts[i].from + k];
        bool was;
        u32* slot = seen.slot(name, &was);
        if (was) continue;
        *slot = 1;
        todo.push(name);
      }
    }
    if (nconsts) *nconsts = closure.n;
    // In order of name digest, so that the order of the file does not matter.
    std::sort(closure.d, closure.d + closure.n, [&](u32 a, u32 b) {
      const int c = memcmp(consts[a].name.b, consts[b].name.b, 16);
      return c ? c < 0 : a < b;
    });
    Sha256 s;
    s.add_u8(0x7E);
    s.add_u32(closure.n);
    for (u32 i = 0; i < closure.n; i++) {
      s.add(consts[closure[i]].name.b, 16);
      s.add(consts[closure[i]].local, 32);
    }
    s.finish(out);
    return true;
  }
};

static void to_hex(const u8 d[32], char out[65]) {
  static const char* hx = "0123456789abcdef";
  for (int i = 0; i < 32; i++) {
    out[2 * i] = hx[d[i] >> 4];
    out[2 * i + 1] = hx[d[i] & 15];
  }
  out[64] = 0;
}

static bool fingerprint(Fingerprints& f, u32 name, char hex[65], u32* nconsts = nullptr) {
  u8 d[32];
  if (!f.run(name, d, nconsts)) return false;
  to_hex(d, hex);
  return true;
}

// Fingerprints of the definitions of Lean releases, made with
// `pluplu --print-pins` from exports of each release.
struct Pin {
  const char* name;
  const char* hex;
  const char* release;
};
static const Pin PINS[] = {
#include "pins.inc"
    {nullptr, nullptr, nullptr}};

static const char* PIN_ROOTS[] = {"Nat.div", "Nat.mod", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor",
                                  "Nat.decidableBallLT", "List.get", "String", "ByteArray", "UInt8.ofNat", "ByteArray.size", "ByteArray.getAsNat!"};

static bool pinned(Fingerprints& f, const char* dotted, bool verbose) {
  u32 name = find_name_path(dotted);
  if (name == NONE) return false;
  char hex[65];
  if (!fingerprint(f, name, hex)) return false;
  for (const Pin* p = PINS; p->name; p++)
    if (strcmp(p->name, dotted) == 0 && strcmp(p->hex, hex) == 0) return true;
  if (verbose) fprintf(stderr, "prelude: %s is not the definition of a known Lean release\n", dotted);
  return false;
}

// Debugging: each constant of a closure with its own digest.
void prelude_print_closure(const char* dotted) {
  u32 name = find_name_path(dotted);
  if (name == NONE) return;
  Fingerprints f;
  u8 d[32];
  bool ok = f.run(name, d);
  printf("# %s: %s\n", dotted, ok ? "ok" : "none");
  for (u32 i = 0; i < f.closure.n; i++) {
    const Fingerprints::Const& c = f.consts[f.closure[i]];
    char hex[65];
    to_hex(c.local, hex);
    // find the name with this digest
    for (u32 n = 1; n < G.nnames; n++) {
      u32* m = f.nmemo.find(n);
      if (m && memcmp(f.digs[*m - 1].b, c.name.b, 16) == 0 && G.decl_of_name[n] != NONE) {
        char* s = name_to_string(n);
        printf("%s %.16s %u\n", s, hex, (unsigned)G.decls[G.decl_of_name[n]].kind);
        xfree(s);
        break;
      }
    }
  }
}

void prelude_print_pins(const char* label) {
  Fingerprints f;
  for (size_t i = 0; i < sizeof PIN_ROOTS / sizeof PIN_ROOTS[0]; i++) {
    u32 name = find_name_path(PIN_ROOTS[i]);
    char hex[65];
    u32 nconsts = 0;
    if (name == NONE || !fingerprint(f, name, hex, &nconsts)) {
      printf("// %s: none in this export\n", PIN_ROOTS[i]);
      continue;
    }
    printf("{\"%s\", \"%s\", \"%s\"},   // %u constants\n", PIN_ROOTS[i], hex, label, nconsts);
  }
}

// ---------------------------------------------------------------------------
// Defining equations, checked by the kernel itself.

struct Equations {
  RK K;
  E x, y, zero, succ;

  void start() {
    K.init();
    K.format = G.format;
    K.quot_init = G.has_quot.load();
    K.begin_task(NONE, false);
    K.cur_is_block = false;
    RStore& S = K.S;
    E nat = S.mk_const(WK.Nat, nullptr, 0);
    x = S.new_local(WK.a, nat);
    y = S.new_local(WK.b, nat);
    zero = S.mk_const(WK.Nat_zero, nullptr, 0);
    succ = S.mk_const(WK.Nat_succ, nullptr, 0);
  }
  E c(u32 name) { return K.S.mk_const(name, nullptr, 0); }
  E s(E a) { return K.S.mk_app(succ, a); }
  E ap(u32 f, E a, E b) { return K.S.mk_app(K.S.mk_app(c(f), a), b); }
  E ap1(u32 f, E a) { return K.S.mk_app(c(f), a); }

  // Check both the polymorphic type and the equations on arbitrary
  // elements and tails. No native list reductions run during admission.
  enum ListOp { LENGTH, CONCAT, SET, GET_D };
  u32 list_op(const char* path, ListOp op) {
    u32 name = find_name_path(path);
    const Decl* d = safe_decl(name);
    if (!d || d->kind != DK_DEF || d->nlp != 1) return NONE;
    u32 p = d->lps[0], dom, body;
    auto list_of = [&](u32 e, u32 i) {
      u32 f, a;
      return g_app(e, &f, &a) && g_const_param(f, WK.List, p) && g_bvar(a, i);
    };
    if (!g_pi(d->type, &dom, &body) || !g_type_of_param(dom, p) ||
        !g_pi(body, &dom, &body) || !list_of(dom, 0)) return NONE;
    if (op == LENGTH) {
      if (!g_const0(body, WK.Nat)) return NONE;
    } else {
      bool indexed = op == SET || op == GET_D;
      if (indexed && (!g_pi(body, &dom, &body) || !g_const0(dom, WK.Nat))) return NONE;
      u32 i = indexed ? 2 : 1;
      if (!g_pi(body, &dom, &body) || !g_bvar(dom, i)) return NONE;
      bool result_ok = op == GET_D ? g_bvar(body, i + 1) : list_of(body, i + 1);
      if (!result_ok) return NONE;
    }

    RStore& S = K.S;
    Lv u = S.lv.param(p);
    E alpha = S.new_local(WK.alpha, S.mk_sort(S.lv.succ(u)));
    auto at_alpha = [&](u32 n) { return S.mk_app(S.mk_const(n, &u, 1), alpha); };
    E head = S.new_local(WK.a, alpha), tail = S.new_local(WK.t, at_alpha(WK.List));
    E nil = at_alpha(WK.List_nil), f = at_alpha(name), ctor = at_alpha(WK.List_cons);
    auto cons = [&](E h, E t) { return S.mk_app(S.mk_app(ctor, h), t); };
    E xs = cons(head, tail);
    if (op == LENGTH)
      return eq(S.mk_app(f, nil), zero) && eq(S.mk_app(f, xs), s(S.mk_app(f, tail))) ? name : NONE;
    E a = S.new_local(WK.b, alpha);
    if (op == CONCAT) {
      auto cat = [&](E l) { return S.mk_app(S.mk_app(f, l), a); };
      return eq(cat(nil), cons(a, nil)) && eq(cat(xs), cons(head, cat(tail))) ? name : NONE;
    }
    auto apply = [&](E l, E i) { return S.mk_app(S.mk_app(S.mk_app(f, l), i), a); };
    if (op == GET_D)
      return eq(apply(xs, zero), head) && eq(apply(xs, s(x)), apply(tail, x)) ? name : NONE;
    return eq(apply(xs, zero), cons(a, tail)) && eq(apply(xs, s(x)), cons(head, apply(tail, x))) ? name : NONE;
  }

  // List.elem uses its BEq instance in the order (needle, head).
  // Check with a variable instance, and with arbitrary elements and tail.
  bool list_elem(u32 elem, u32 cmp) {
    const Decl* d = safe_decl(elem);
    const Decl* b = safe_decl(cmp);
    const u32 beq = find_name_path("BEq"), either = find_name_path("Bool.or");
    const Decl* cl = safe_decl(beq);
    if (!d || d->kind != DK_DEF || d->nlp != 1 || !b || b->nlp != 1 || !cl || cl->nlp != 1) return false;
    const u32 ctors[] = {WK.Bool_false, WK.Bool_true};
    const Decl* boolean = induct_decl(WK.Bool, 0, 0, ctors, 2);
    if (!boolean || !g_sort_closed(boolean->type, 1) ||
        !ctor_decl(WK.Bool_false, WK.Bool, 0, 0, 0, 0) ||
        !ctor_decl(WK.Bool_true, WK.Bool, 1, 0, 0, 0) ||
        !fn_decl(either, WK.Bool, WK.Bool, WK.Bool)) return false;
    u32 dom, body;
    if (!g_pi(cl->type, &dom, &body) || !g_type_of_param(dom, cl->lps[0]) ||
        !g_type_of_param(body, cl->lps[0])) return false;
    // Both have arguments α, BEq α, α. The last is List α for
    // membership and α for the comparison.
    auto type = [&](const Decl* f, bool list) {
      u32 p = f->lps[0], fn, arg;
      if (!g_pi(f->type, &dom, &body) || !g_type_of_param(dom, p) ||
          !g_pi(body, &dom, &body) || !g_app(dom, &fn, &arg) ||
          !g_const_param(fn, beq, p) || !g_bvar(arg, 0) ||
          !g_pi(body, &dom, &body) || !g_bvar(dom, 1) ||
          !g_pi(body, &dom, &body) || !g_const0(body, WK.Bool)) return false;
      if (!list) return g_bvar(dom, 2);
      return g_app(dom, &fn, &arg) && g_const_param(fn, WK.List, p) && g_bvar(arg, 2);
    };
    if (!type(d, true) || !type(b, false)) return false;
    RStore& S = K.S;
    Lv u = S.lv.param(d->lps[0]);
    E alpha = S.new_local(WK.alpha, S.mk_sort(S.lv.succ(u)));
    auto at_alpha = [&](u32 n) { return S.mk_app(S.mk_const(n, &u, 1), alpha); };
    E inst = S.new_local(WK.a, at_alpha(beq)), a = S.new_local(WK.b, alpha);
    E h = S.new_local(WK.a, alpha), t = S.new_local(WK.t, at_alpha(WK.List));
    auto call = [&](u32 f, E arg) { return S.mk_app(S.mk_app(S.mk_app(at_alpha(f), inst), a), arg); };
    E xs = S.mk_app(S.mk_app(at_alpha(WK.List_cons), h), t);
    E truth = c(WK.Bool_true), falsity = c(WK.Bool_false), v = S.new_local(WK.b, c(WK.Bool));
    return eq(ap(either, truth, v), truth) && eq(ap(either, falsity, v), v) &&
           eq(call(elem, at_alpha(WK.List_nil)), falsity) &&
           eq(call(elem, xs), ap(either, call(cmp, h), call(elem, t)));
  }

  // For an arbitrary α : Type u and instance, verify the two reductions
  // on cons. The empty-list case is deliberately left to the definition.
  bool list_get(u32 name) {
    const Decl* d = safe_decl(name);
    if (!d || d->kind != DK_DEF || d->nlp != 1 || !list_shape()) return false;
    const u32 p = d->lps[0];
    u32 dom, body, inst, f, a;
    if (!g_pi(d->type, &dom, &body) || !g_type_of_param(dom, p) ||
        !g_pi(body, &dom, &body) || !g_app(dom, &inst, &a) || !g_bvar(a, 0) ||
        !g_pi(body, &dom, &body) || !g_app(dom, &f, &a) ||
        !g_const_param(f, WK.List, p) || !g_bvar(a, 1) ||
        !g_pi(body, &dom, &body) || !g_const0(dom, WK.Nat) || !g_bvar(body, 3)) return false;
    const Row& cls = G.nodes[strip(inst)];
    if (node_tag(cls.w) != T_CONST || cls.a != find_name_path("Inhabited") ||
        const_levels(cls)[0] != 1 || !level_is_param_succ(const_levels(cls)[1], p)) return false;

    RStore& S = K.S;
    Lv u = S.lv.param(p), v = S.lv.succ(u);
    E alpha = S.new_local(WK.alpha, S.mk_sort(v));
    auto at_alpha = [&](u32 n) { return S.mk_app(S.mk_const(n, &u, 1), alpha); };
    E instance = S.new_local(WK.f, S.mk_app(S.mk_const(cls.a, &v, 1), alpha));
    E head = S.new_local(WK.a, alpha);
    E tail = S.new_local(WK.t, at_alpha(WK.List));
    E cons = S.mk_app(S.mk_app(at_alpha(WK.List_cons), head), tail);
    E get = S.mk_app(at_alpha(name), instance);
    E lhs = S.mk_app(get, cons);
    return eq(S.mk_app(lhs, zero), head) &&
           eq(S.mk_app(lhs, s(x)), S.mk_app(S.mk_app(get, tail), x));
  }

  // The two sides are convertible, by unfolding alone. Anything else, a
  // failure included, means the equation is not established.
  bool eq(E l, E r) {
    K.fuel = 4000000;
    bool ok = false;
    const bool left = attempt(g_escape, [&] {
      try {
        ok = K.is_def_eq(l, r);
      } catch (KernelError&) {
      } catch (OutOfFuel&) {
      } catch (NeedNames&) {
      }
    });
    if (left) ok = false;
    K.fuel = ~0ull;
    return ok;
  }
};

void prelude_admit(bool verbose) {
  P = Prelude();
  Fingerprints prints;
  P.nat_ok = nat_shape();
  if (P.nat_ok) {
    Equations* Q = new Equations();
    Q->start();
    E x = Q->x, y = Q->y, Z = Q->zero;
    auto S1 = [&](E a) { return Q->s(a); };
    auto has = [&](u32 name) { return safe_decl(name) != nullptr; };
    u32 N = WK.Nat, B = WK.Bool;
    // Nat.add x 0 = x,  Nat.add x (y+1) = (Nat.add x y)+1
    if (fn_decl(WK.Nat_add, N, N, N) && Q->eq(Q->ap(WK.Nat_add, x, Z), x) &&
        Q->eq(Q->ap(WK.Nat_add, x, S1(y)), S1(Q->ap(WK.Nat_add, x, y))))
      P.native |= 1u << OP_ADD;
    // Nat.pred 0 = 0,  Nat.pred (x+1) = x,  Nat.sub x 0 = x,  Nat.sub x (y+1) = Nat.pred (Nat.sub x y)
    u32 pred = find_name_path("Nat.pred");
    if (pred != NONE && has(pred) && fn_decl(WK.Nat_sub, N, N, N) && Q->eq(Q->ap1(pred, Z), Z) &&
        Q->eq(Q->ap1(pred, S1(x)), x) && Q->eq(Q->ap(WK.Nat_sub, x, Z), x) &&
        Q->eq(Q->ap(WK.Nat_sub, x, S1(y)), Q->ap1(pred, Q->ap(WK.Nat_sub, x, y))))
      P.native |= 1u << OP_SUB;
    // Nat.mul x 0 = 0,  Nat.mul x (y+1) = Nat.add (Nat.mul x y) x
    if (P.op(OP_ADD) && fn_decl(WK.Nat_mul, N, N, N) && Q->eq(Q->ap(WK.Nat_mul, x, Z), Z) &&
        Q->eq(Q->ap(WK.Nat_mul, x, S1(y)), Q->ap(WK.Nat_add, Q->ap(WK.Nat_mul, x, y), x)))
      P.native |= 1u << OP_MUL;
    // Nat.pow x 0 = 1,  Nat.pow x (y+1) = Nat.mul (Nat.pow x y) x
    if (P.op(OP_MUL) && fn_decl(WK.Nat_pow, N, N, N) && Q->eq(Q->ap(WK.Nat_pow, x, Z), S1(Z)) &&
        Q->eq(Q->ap(WK.Nat_pow, x, S1(y)), Q->ap(WK.Nat_mul, Q->ap(WK.Nat_pow, x, y), x)))
      P.native |= 1u << OP_POW;
    if (has(WK.Bool_true) && has(WK.Bool_false)) {
      E T = Q->c(WK.Bool_true), F = Q->c(WK.Bool_false);
      // Nat.beq: both zero, one zero, both successors
      if (fn_decl(WK.Nat_beq, N, N, B) && Q->eq(Q->ap(WK.Nat_beq, Z, Z), T) &&
          Q->eq(Q->ap(WK.Nat_beq, Z, S1(y)), F) && Q->eq(Q->ap(WK.Nat_beq, S1(x), Z), F) &&
          Q->eq(Q->ap(WK.Nat_beq, S1(x), S1(y)), Q->ap(WK.Nat_beq, x, y)))
        P.native |= 1u << OP_BEQ;
      if (fn_decl(WK.Nat_ble, N, N, B) && Q->eq(Q->ap(WK.Nat_ble, Z, Z), T) &&
          Q->eq(Q->ap(WK.Nat_ble, Z, S1(y)), T) && Q->eq(Q->ap(WK.Nat_ble, S1(x), Z), F) &&
          Q->eq(Q->ap(WK.Nat_ble, S1(x), S1(y)), Q->ap(WK.Nat_ble, x, y)))
        P.native |= 1u << OP_BLE;
    }
    E two = S1(S1(Z));
    // Nat.shiftLeft x 0 = x,  Nat.shiftLeft x (y+1) = Nat.shiftLeft (Nat.mul 2 x) y
    if (P.op(OP_MUL) && fn_decl(WK.Nat_shiftLeft, N, N, N) && Q->eq(Q->ap(WK.Nat_shiftLeft, x, Z), x) &&
        Q->eq(Q->ap(WK.Nat_shiftLeft, x, S1(y)), Q->ap(WK.Nat_shiftLeft, Q->ap(WK.Nat_mul, two, x), y)))
      P.native |= 1u << OP_SHL;
    // No equations on variables for these: the definitions of known releases.
    static const struct { const char* name; u32 op; } pins[] = {
        {"Nat.div", OP_DIV}, {"Nat.mod", OP_MOD}, {"Nat.gcd", OP_GCD},
        {"Nat.land", OP_LAND}, {"Nat.lor", OP_LOR}, {"Nat.xor", OP_XOR}};
    for (auto& p : pins) {
      u32 name = find_name_path(p.name);
      if (name == NONE || !fn_decl(name, N, N, N)) continue;
      if (pinned(prints, p.name, verbose)) P.native |= 1u << p.op;
    }
    // Nat.shiftRight x 0 = x,  Nat.shiftRight x (y+1) = Nat.div (Nat.shiftRight x y) 2
    if (P.op(OP_DIV) && fn_decl(WK.Nat_shiftRight, N, N, N) && Q->eq(Q->ap(WK.Nat_shiftRight, x, Z), x) &&
        Q->eq(Q->ap(WK.Nat_shiftRight, x, S1(y)), Q->ap(WK.Nat_div, Q->ap(WK.Nat_shiftRight, x, y), two)))
      P.native |= 1u << OP_SHR;
    // Older releases had separate isTrue and isFalse constructors.
    u32 intro = find_name_path("Decidable.intro");
    if (ctor_decl(intro, find_name_path("Decidable"), 0, 1, 2, 0) && pinned(prints, "Nat.decidableBallLT", verbose)) {
      P.ball_lt = find_name_path("Nat.decidableBallLT");
      P.dec_intro = intro;
    }
    u32 getter = find_name_path("List.get!Internal");
    if (Q->list_get(getter)) P.list_get = getter;
    if (list_shape()) {
      u32 elem = find_name_path("List.elem"), cmp = find_name_path("BEq.beq");
      if (Q->list_elem(elem, cmp)) { P.list_elem = elem; P.beq = cmp; }
      P.list_length = Q->list_op("List.length", Equations::LENGTH);
      P.list_concat = Q->list_op("List.concat", Equations::CONCAT);
      P.list_set = Q->list_op("List.set", Equations::SET);
      P.list_get_d = Q->list_op("List.getD", Equations::GET_D);
      // The recursive Fin index carries a dependent proof. Pin the
      // entire definition, including Fin.mk and the bound on its value.
      if (pinned(prints, "List.get", verbose)) {
        P.list_get_fin = find_name_path("List.get");
        P.fin_mk = find_name_path("Fin.mk");
      }
    }
    delete Q;
  }

  // Strings and byte arrays.
  bool str_pinned = safe_decl(WK.String) && pinned(prints, "String", verbose);
  if (G.format < 32) {
    // Lean 4.37: every rule for a string literal goes through
    // `String.ofList [Char.ofNat c₁, ..]`, so the literal is that term.
    if (oflist_shape()) {
      P.str = STR_OK;
      P.str_by_oflist = true;
      P.str_expand = true;
    } else if (str_pinned) {
      P.str = STR_OK;
    } else {
      P.str = string_shape() ? STR_UNKNOWN : STR_BAD;
    }
  } else {
    // Lean 4.38: a byte array literal is a `ByteArray` of this export, and a
    // string literal is `String.ofByteArray bytes proof`, which needs the
    // bytes to be valid for this export's `String`. Both types, and the
    // functions the kernel computes on the literals, must be a release's.
    bool ba_pinned = safe_decl(WK.ByteArray) && pinned(prints, "ByteArray", verbose);
    P.bytes = ba_pinned ? STR_OK : bytes_shape() ? STR_UNKNOWN : STR_BAD;
    P.str = str_pinned && ba_pinned ? STR_OK : string_shape() ? STR_UNKNOWN : STR_BAD;
    if (ba_pinned && P.nat_ok) {
      P.bytes_data = safe_decl(WK.UInt8_ofNat) && pinned(prints, "UInt8.ofNat", verbose);
      P.ba_size = safe_decl(WK.ByteArray_size) && pinned(prints, "ByteArray.size", verbose);
      P.ba_get = safe_decl(WK.ByteArray_getAsNat) && pinned(prints, "ByteArray.getAsNat!", verbose);
    }
  }
  if (verbose) {
    static const char* names[OP_COUNT] = {"add", "sub", "mul", "pow", "gcd", "mod", "div", "beq", "ble",
                                          "land", "lor", "xor", "shiftLeft", "shiftRight"};
    fprintf(stderr, "prelude: Nat %s; native:", P.nat_ok ? "ok" : "not Lean's");
    for (u32 i = 0; i < OP_COUNT; i++)
      if (P.op(i)) fprintf(stderr, " %s", names[i]);
    if (P.ball_lt != NONE) fprintf(stderr, " ballLT");
    if (P.list_elem != NONE) fprintf(stderr, " listElem");
    if (P.list_length != NONE) fprintf(stderr, " listLength");
    if (P.list_concat != NONE) fprintf(stderr, " listConcat");
    if (P.list_set != NONE) fprintf(stderr, " listSet");
    if (P.list_get_d != NONE) fprintf(stderr, " listGetD");
    if (P.list_get_fin != NONE) fprintf(stderr, " listGetFin");
    if (P.list_get != NONE) fprintf(stderr, " listGet");
    static const char* st[3] = {"not Lean's", "ok", "unknown"};
    fprintf(stderr, "; String %s%s; ByteArray %s%s%s%s\n", st[P.str], P.str_by_oflist ? " (ofList)" : "",
            st[P.bytes], P.bytes_data ? " +data" : "", P.ba_size ? " +size" : "", P.ba_get ? " +get" : "");
  }
}
