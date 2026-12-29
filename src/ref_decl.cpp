// The reference kernel's declarations: what Lean's replay (Lean/Replay.lean)
// and kernel/environment.cpp, kernel/quot.cpp do with each constant of the
// export. A record is checked against the whole file: every other safe
// declaration is in scope, and the scheduler rules out circular references.
#include "order.h"
#include "ref.h"
#include "ref_ind.h"

// The file's declaration of this name, if it has a safe one.
static const Decl* stored(u32 name) { return stored_decl(name); }

static bool same_list(const u32* a, const u32* b, u32 n) {
  for (u32 i = 0; i < n; i++)
    if (a[i] != b[i]) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Axioms, definitions, theorems, opaque constants.

void RK::check_constant_val(const Decl* d) {
  // The file declares a name once; names the kernel makes are checked by the
  // inductive block that makes them.
  for (u32 i = 0; i < d->nlp; i++)
    for (u32 j = i + 1; j < d->nlp; j++)
      if (d->lps[i] == d->lps[j]) kfail("duplicate universe level parameter");
  E type = S.import(d->type);
  E sort = check(type, d->lps, d->nlp);
  ensure_sort(sort);
}

void RK::check_plain(const Decl* d) {
  check_constant_val(d);
  E type = S.import(d->type);
  if (d->kind == DK_THM && !is_prop(type)) kfail("theorem type is not a proposition");
  if (d->kind == DK_AXIOM) return;
  E val = S.import(d->value);
  E val_type = check(val, d->lps, d->nlp);
  if (!is_def_eq(val_type, type)) kfail("the value's type does not match the declared type");
}

// ---------------------------------------------------------------------------
// Quotients.

static void check_eq_type(RK& K) {
  RStore& S = K.S;
  const Decl* eq = K.get(WK.Eq);
  if (eq->kind != DK_INDUCT) kfail("quot: the environment does not have the 'Eq' type");
  if (eq->nlp != 1) kfail("quot: unexpected number of universe parameters at 'Eq'");
  const u32* ctors = eq->ext + 1 + eq->ext[0];
  if (ctors[0] != 1) kfail("quot: unexpected number of constructors for 'Eq'");
  E prop = S.mk_sort(S.lv.zero);
  {
    Lv u = S.lv.param(eq->lps[0]);
    E alpha = S.new_local(WK.alpha, S.mk_sort(u));
    E expected = S.mk_binding(false, &alpha, 1, S.mk_pi(WK.a, alpha, S.mk_pi(WK.a, alpha, prop)));
    if (!S.eq(expected, K.ci_type(eq))) kfail("quot: 'Eq' has an unexpected type");
  }
  {
    const Decl* refl = K.get(ctors[1]);
    if (refl->nlp == 0) kfail("quot: unexpected type for the constructor of 'Eq'");
    Lv u = S.lv.param(refl->lps[0]);
    E alpha = S.new_local(WK.alpha, S.mk_sort(u));
    E a = S.new_local(WK.a, alpha);
    E eqc = S.mk_const(WK.Eq, &u, 1);
    E app = S.mk_app(S.mk_app(S.mk_app(eqc, alpha), a), a);
    E fv[2] = {alpha, a};
    E expected = S.mk_binding(false, fv, 2, app);
    if (!S.eq(K.ci_type(refl), expected)) kfail("quot: unexpected type for the constructor of 'Eq'");
  }
}

// Something about a record that Lean 4.38 rejects. Lean 4.37 made a block from
// the record it came to first, which depends on the names' hashes; it took the
// constants that this one lists whatever they were, unsafe ones as well, and
// did not compare the types it made with their records. The two kernels here
// go by the records, so that such a file of format 3.1 is not for them.
[[noreturn]] static void stray(const RK& K, const char* why) {
  if (K.format < 32) decline("%s; Lean 4.37 might not mind", why);
  kfail(why);
}
// Does the file state a constant of this name, be it unsafe?
static bool mentioned(u32 name) { return name < G.nnames && G.decl_at(name) != NONE; }

void RK::check_quot(const Decl* d) {
  u32 qnames[4] = {WK.Quot, WK.Quot_mk, WK.Quot_lift, WK.Quot_ind};
  u32 which = 4;
  for (u32 i = 0; i < 4; i++)
    if (qnames[i] == d->name) which = i;
  if (which == 4) stray(*this, "not a quotient constant");
  // `Eq` first, then the four constants at once: none may be declared otherwise.
  check_eq_type(*this);
  for (u32 i = 0; i < 4; i++) {
    const Decl* o = stored(qnames[i]);
    if (o && o->kind != DK_QUOT) kfail("a quotient constant is declared as something else");
  }
  // The constants as kernel/quot.cpp makes them.
  Lv u = S.lv.param(WK.u);
  Lv v = S.lv.param(WK.v);
  E prop = S.mk_sort(S.lv.zero);
  E sort_u = S.mk_sort(u);
  auto arrow = [&](E a, E b) { return S.mk_pi(WK.a, a, b); };
  auto app2 = [&](E f, E a, E b) { return S.mk_app(S.mk_app(f, a), b); };
  auto app3 = [&](E f, E a, E b, E c) { return S.mk_app(S.mk_app(S.mk_app(f, a), b), c); };
  E quot_c = S.mk_const(WK.Quot, &u, 1);
  E quot_mk_c = S.mk_const(WK.Quot_mk, &u, 1);
  E alpha = S.new_local(WK.alpha, sort_u);
  E r = S.new_local(WK.r, arrow(alpha, arrow(alpha, prop)));
  E quot_r = app2(quot_c, alpha, r);
  E a = S.new_local(WK.a, alpha);
  E type = NONE;
  u32 want_lps[2] = {WK.u, WK.v};
  u32 want_nlp = 1;
  switch (which) {
    case 0: {   // Quot.{u} {α : Sort u} (r : α → α → Prop) : Sort (max 1 u); Sort u in Lean 4.37
      E fv[2] = {alpha, r};
      type = S.mk_binding(false, fv, 2, format >= 32 ? S.mk_sort(S.lv.mk_max(S.lv.one, u)) : sort_u);
      break;
    }
    case 1: {   // Quot.mk.{u} {α : Sort u} (r : α → α → Prop) (a : α) : @Quot.{u} α r
      E fv[3] = {alpha, r, a};
      type = S.mk_binding(false, fv, 3, quot_r);
      break;
    }
    case 2: {   // Quot.lift.{u, v} {α} {r} {β : Sort v} (f : α → β) :
                //   (∀ a b : α, r a b → f a = f b) → @Quot.{u} α r → β
      E beta = S.new_local(WK.beta, S.mk_sort(v));
      E f = S.new_local(WK.f, arrow(alpha, beta));
      E b = S.new_local(WK.b, alpha);
      E r_a_b = app2(r, a, b);
      E eq_v = S.mk_const(WK.Eq, &v, 1);
      E f_a_eq_f_b = app3(eq_v, beta, S.mk_app(f, a), S.mk_app(f, b));
      E ab[2] = {a, b};
      E sanity = S.mk_binding(false, ab, 2, arrow(r_a_b, f_a_eq_f_b));
      E fv[4] = {alpha, r, beta, f};
      type = S.mk_binding(false, fv, 4, arrow(sanity, arrow(quot_r, beta)));
      want_nlp = 2;
      break;
    }
    default: {  // Quot.ind.{u} {α} {r} {β : @Quot.{u} α r → Prop} :
                //   (∀ a : α, β (@Quot.mk.{u} α r a)) → ∀ q : @Quot.{u} α r, β q
      E beta = S.new_local(WK.beta, arrow(quot_r, prop));
      E quot_mk_a = app3(quot_mk_c, alpha, r, a);
      E all_quot = S.mk_binding(false, &a, 1, S.mk_app(beta, quot_mk_a));
      E q = S.new_local(WK.q, quot_r);
      E beta_q = S.mk_app(beta, q);
      E fv[3] = {alpha, r, beta};
      type = S.mk_binding(false, fv, 3, S.mk_pi(WK.mk, all_quot, S.mk_binding(false, &q, 1, beta_q)));
      break;
    }
  }
  static const u32 kinds[4] = {QK_TYPE, QK_CTOR, QK_LIFT, QK_IND};
  if (d->nlp != want_nlp || !same_list(d->lps, want_lps, want_nlp))
    kfail("invalid quotient constant: universe parameters");
  if (d->n1 != kinds[which]) kfail("invalid quotient constant: kind");
  if (!S.eq(type, S.import(d->type))) kfail("invalid quotient constant: type");
}

// ---------------------------------------------------------------------------
// Inductive types, constructors and recursors.
//
// Lean replays a block when it first meets one of its types, from the stored
// types and the stored constructors they list, and afterwards compares every
// stored type, constructor and recursor with the one the kernel made. Here
// each type's record checks that the block is the same from where it stands;
// the record of the block's first type then runs the kernel.

void RK::check_induct_record(u32 task, const Decl* T) {
  const u32* all = T->ext;
  u32 nall = all[0];
  bool listed = false;
  for (u32 i = 0; i < nall; i++)
    if (all[1 + i] == T->name) listed = true;
  if (!listed && nall) stray(*this, "inductive type is not listed in its own `all` field");
  if (!listed) kfail("inductive type with an empty `all` field");
  for (u32 i = 0; i < nall; i++) {
    const Decl* X = stored(all[1 + i]);
    if (!X || X->kind != DK_INDUCT) {
      const char* why = "a member of the `all` field is not a stored inductive type";
      if (mentioned(all[1 + i])) stray(*this, why);
      kfail(why);
    }
    // The kernel gives every type of the block the same `all`, universe
    // parameters and number of parameters: the stored ones have to agree.
    if (X->ext[0] != nall || !same_list(X->ext + 1, all + 1, nall))
      stray(*this, "invalid inductive type: `all` fields of a block differ");
    if (X->nlp != T->nlp || !same_list(X->lps, T->lps, T->nlp))
      stray(*this, "invalid inductive type: universe parameters of a block differ");
    if (X->n1 != T->n1) stray(*this, "invalid inductive type: numbers of parameters of a block differ");
  }
  const u32* ctors = all + 1 + nall;
  for (u32 j = 0; j < ctors[0]; j++) {
    const Decl* C = stored(ctors[1 + j]);
    if (C && C->kind == DK_CTOR) continue;
    const char* why = "a listed constructor is not a stored constructor";
    if (!C && mentioned(ctors[1 + j])) stray(*this, why);
    kfail(why);
  }
  if (all[1] != T->name) return;   // the block's first type runs the kernel
  // The second try is not within the handler, for it may be left for good.
  bool need_names = false;
  try {
    check_block(task, T, false);
  } catch (NeedNames&) {
    need_names = true;
  }
  if (need_names) check_block(task, T, true);
}

static void compare_ctor(RK& K, const Decl* gen, const Decl* st) {
  RStore& S = K.S;
  if (gen->nlp != st->nlp || !same_list(gen->lps, st->lps, gen->nlp)) kfail("invalid constructor: universe parameters");
  if (gen->n1 != st->n1) kfail("invalid constructor: inductive type");
  if (gen->n2 != st->n2) kfail("invalid constructor: index");
  if (gen->n3 != st->n3) kfail("invalid constructor: number of parameters");
  if (gen->n4 != st->n4) kfail("invalid constructor: number of fields");
  if (!S.eq(gen->type, S.import(st->type))) kfail("invalid constructor: type");
}

static void compare_rec(RK& K, const Decl* gen, const Decl* st) {
  RStore& S = K.S;
  if (gen->nlp != st->nlp || !same_list(gen->lps, st->lps, gen->nlp)) kfail("invalid recursor: universe parameters");
  if (gen->ext[0] != st->ext[0] || !same_list(gen->ext + 1, st->ext + 1, gen->ext[0])) kfail("invalid recursor: `all` field");
  if (gen->n1 != st->n1) kfail("invalid recursor: number of parameters");
  if (gen->n2 != st->n2) kfail("invalid recursor: number of indices");
  if (gen->n3 != st->n3) kfail("invalid recursor: number of motives");
  if (gen->n4 != st->n4) kfail("invalid recursor: number of minor premises");
  if ((gen->flags ^ st->flags) & RF_K) kfail("invalid recursor: K flag");
  const u32* gr = gen->ext + 1 + gen->ext[0];
  const u32* sr = st->ext + 1 + st->ext[0];
  if (gr[0] != sr[0]) kfail("invalid recursor: number of rules");
  if (!S.eq(gen->type, S.import(st->type))) kfail("invalid recursor: type");
  for (u32 i = 0; i < gr[0]; i++) {
    if (gr[1 + 3 * i] != sr[1 + 3 * i]) kfail("invalid recursor: constructor of a rule");
    if (gr[2 + 3 * i] != sr[2 + 3 * i]) kfail("invalid recursor: number of fields of a rule");
    if (!S.eq(gr[3 + 3 * i], S.import(sr[3 + 3 * i]))) kfail("invalid recursor: right-hand side of a rule");
  }
}

void RK::find_marks() {
  marks = {WK.nested, WK.outParam, WK.semiOutParam, WK.optParam, WK.autoParam};
  if (!early) return;
  static const char* const names[] = {"_nested", "outParam", "semiOutParam", "optParam", "autoParam"};
  u32* const at = (u32*)&marks;
  for (u32 i = 0; i < 5; i++)
    if (const u32 id = find_name_path(names[i]); id != NONE) at[i] = id;
}

void RK::check_block(u32 task, const Decl* T, bool names_apart) {
  begin_task(task, names_apart);
  find_marks();
  cur_is_block = true;
  cur_block = (u32)(T - G.decls);
  const u32* all = T->ext;
  u32 nall = all[0];
  IndDecl D;
  D.lps = T->lps;
  D.nlp = T->nlp;
  D.nparams = T->n1;
  // The stored records of what the kernel is about to make are not in scope.
  for (u32 i = 0; i < nall; i++) {
    const Decl* M = stored(all[1 + i]);
    hidden.put(M->name, 1);
    const Decl* R = stored(S.names.str(M->name, "rec"));
    if (R && R->kind == DK_REC) hidden.put(R->name, 1);
    const u32* ctors = M->ext + 1 + M->ext[0];
    for (u32 j = 0; j < ctors[0]; j++) {
      const Decl* C = stored(ctors[1 + j]);
      if (!C || C->kind != DK_CTOR) kfail("a listed constructor is not a stored constructor");
      hidden.put(C->name, 1);
    }
  }
  for (u32 i = 0; i < nall; i++) {
    const Decl* M = stored(all[1 + i]);
    IT it;
    it.name = M->name;
    it.type = S.import(M->type);
    it.impred = (M->flags & IF_IMPREDICATIVE) != 0;
    it.is_k = (M->flags & IF_K) != 0;
    it.projs = (M->flags & IF_PROJECTIONS) != 0;
    it.eta = (M->flags & IF_ETA) != 0;
    it.large = (M->flags & IF_LARGE_ELIM) != 0;
    it.is_rec_hint = (M->flags & IF_REC) != 0;
    it.reflexive_hint = (M->flags & IF_REFLEXIVE) != 0;
    it.c0 = D.cname.n;
    const u32* ctors = M->ext + 1 + M->ext[0];
    it.nc = ctors[0];
    for (u32 j = 0; j < ctors[0]; j++) {
      const Decl* C = stored(ctors[1 + j]);
      D.cname.push(C->name);
      D.ctype.push(S.import(C->type));
    }
    D.types.push(it);
  }

  ref_add_inductive(*this, D);

  // What the kernel made against what the file states.
  for (u32 i = 0; i < nall; i++) {
    const Decl* M = stored(all[1 + i]);
    const Decl* gen = env->find(M->name);
    if (!gen || gen->kind != DK_INDUCT) kfail("invalid inductive type");
    const char* why = nullptr;
    if (gen->n2 != M->n2) why = "invalid inductive type: number of indices";
    else if (gen->n3 != M->n3) why = "invalid inductive type: number of nested occurrences";
    else if ((gen->flags ^ M->flags) & IF_REC) why = "invalid inductive type: isRec";
    else if (format < 32 && ((gen->flags ^ M->flags) & IF_REFLEXIVE)) why = "invalid inductive type: isReflexive";
    if (why && M->name == WK.Quot) kfail(why);   // the one that Lean 4.37 compares: see quot_comes_out
    if (why) stray(*this, why);
    const u32* ctors = M->ext + 1 + M->ext[0];
    for (u32 j = 0; j < ctors[0]; j++) {
      const Decl* C = stored(ctors[1 + j]);
      const Decl* gc = env->find(C->name);
      if (!gc || gc->kind != DK_CTOR) kfail("no such constructor");
      compare_ctor(*this, gc, C);
    }
  }
  for (u32 i = 0; i < env->ds.n; i++) {
    const Decl* gen = env->ds[i];
    if (gen->kind != DK_REC) continue;
    const Decl* st = stored(gen->name);
    if (early && (!st || st->task != task)) decline("a recursor is not stated with its block");
    if (!st) continue;          // made by the kernel, not stated by the file
    if (st->kind != DK_REC) kfail("a recursor's name is declared as something else");
    compare_rec(*this, gen, st);
  }
}

// A stored constructor must be one the kernel makes: its type lists it.
void RK::check_ctor_record(const Decl* C) {
  const Decl* I = stored(C->n1);
  if (!I || I->kind != DK_INDUCT) kfail("no such constructor: its inductive type is not stored");
  const u32* ctors = I->ext + 1 + I->ext[0];
  for (u32 j = 0; j < ctors[0]; j++)
    if (ctors[1 + j] == C->name) return;
  kfail("no such constructor: its inductive type does not list it");
}

// The stored type with whose block the kernel makes a recursor of this name:
// `I.rec` for a stored type, or `I.rec_N` for an auxiliary type of a nested
// block whose first type is I. Null if there is none.
static const Decl* type_of_recursor(u32 name) {
  if (name == 0 || name >= G.nnames) return nullptr;
  const NameEnt& e = G.names[name];
  if (name_kind(e) != NK_STR) return nullptr;
  const Decl* I = stored(e.pre);
  if (!I || I->kind != DK_INDUCT) return nullptr;
  u32 len = name_len(e);
  const u8* s = e.str;
  if (len == 3 && !memcmp(s, "rec", 3)) return I;
  if (len > 4 && !memcmp(s, "rec_", 4)) {
    // rec_N with N as Lean prints it: no sign, no leading zero
    u64 idx = 0;
    bool ok = s[4] != '0';
    for (u32 i = 4; ok && i < len; i++) {
      if (s[i] < '0' || s[i] > '9' || idx > 0xFFFFFFFFull) ok = false;
      else idx = idx * 10 + (u64)(s[i] - '0');
    }
    if (ok && idx >= 1 && idx <= I->n3 && I->ext[1] == I->name) return I;
  }
  return nullptr;
}

void RK::check_rec_record(const Decl* R) {
  if (!type_of_recursor(R->name)) kfail("no such recursor");
}

void RK::check_missing_recursor(u32 name) {
  if (!stored(name))   // a record that says unsafe or partial counts for nothing
    if (const Decl* I = type_of_recursor(name))
      if (!(cur_is_block && rep_of(I) == cur_block)) decline("a recursor is used that the file does not state");
}

void RK::unknown_constant(u32 name) {
  // Lean makes the recursors of a block even if the file does not state them,
  // and all four quotient constants if it states one. Later declarations may
  // use them.
  if (!stored(name)) {
    check_missing_recursor(name);
    if (quot_init && (name == WK.Quot || name == WK.Quot_mk || name == WK.Quot_lift || name == WK.Quot_ind))
      decline("a quotient constant is used that the file does not state");
  }
  kfail("unknown constant");
}

// ---------------------------------------------------------------------------

void RK::check_task(u32 task, u32 typed_steps) {
  const Task& t = G.tasks[task];
  typed = typed_steps;
  if (t.kind == TK_DECL) {
    const Decl* d = &G.decls[t.first];
    if (d->safety != SAFE) return;   // unsafe and partial constants are not replayed
    failed_decl = d;
    switch (d->kind) {
      case DK_AXIOM: case DK_DEF: case DK_THM: case DK_OPAQUE:
        begin_task(task, false);
        cur_is_block = false;
        check_plain(d);
        break;
      case DK_QUOT:
        begin_task(task, false);
        cur_is_block = false;
        check_quot(d);
        break;
      default:
        kfail("unexpected record");
    }
    return;
  }
  u32 at = t.first;
  for (u32 i = 0; i < t.ntypes; i++, at++) {
    const Decl* d = &G.decls[at];
    if (d->safety != SAFE) continue;
    failed_decl = d;
    check_induct_record(task, d);
  }
  for (u32 i = 0; i < t.nctors; i++, at++) {
    const Decl* d = &G.decls[at];
    if (d->safety != SAFE) continue;
    failed_decl = d;
    check_ctor_record(d);
  }
  for (u32 i = 0; i < t.nrecs; i++, at++) {
    const Decl* d = &G.decls[at];
    if (d->safety != SAFE) continue;
    failed_decl = d;
    check_rec_record(d);
  }
}
