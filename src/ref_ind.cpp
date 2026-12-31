// The reference kernel's inductive types: Lean 4.38's kernel/inductive.cpp
// (add_inductive, elim_nested_inductive_fn, add_inductive_fn), step by step.
#include "order.h"
#include "ref.h"
#include "ref_ind.h"

#define MEMO_KEY(e, off) (((u64)(off) << 32) | (u64)(e))

namespace {

struct Ind {
  RK& K;
  RStore& S;
  IndDecl& D;
  explicit Ind(RK& k, IndDecl& d) : K(k), S(k.S), D(d) { classic = k.format < 32; }

  // ------------------------------------------------------------------------
  // Traversals.

  // Is there a subterm for which pred holds?
  template <class F> bool any_rec(E e, F& pred) {
    CHECK_STACK();
    if (pred(e)) return true;
    Node x = S.n[e];
    u32 t = x.w & 15u;
    switch (t) {
      case T_APP: case T_LAM: case T_PI: case T_LET: case T_PROJ: case T_MDATA: break;
      default: return false;
    }
    bool found;
    u32* slot = K.c_visit.slot(e, &found);
    if (found) return false;
    *slot = 1;
    K.tick();
    switch (t) {
      case T_APP: return any_rec(x.a, pred) || any_rec(x.b, pred);
      case T_LAM: case T_PI: return any_rec(x.a, pred) || any_rec(x.b, pred);
      case T_LET: return any_rec(x.a, pred) || any_rec(x.b, pred) || any_rec(x.c, pred);
      case T_PROJ: return any_rec(x.c, pred);
      default: return any_rec(x.a, pred);
    }
  }
  template <class F> bool any(E e, F&& pred) {
    K.c_visit.clear();
    return any_rec(e, pred);
  }

  // Lean's replace: f first, then the children, in Lean's order.
  template <class F> E replace_rec(E e, u32 offset, F& f) {
    CHECK_STACK();
    u64 key = MEMO_KEY(e, offset);
    if (u32* m = K.c_replace.find(key)) return *m;
    K.tick();
    E r;
    if (!f(e, offset, &r)) {
      Node x = S.n[e];
      switch (x.w & 15u) {
        case T_MDATA: {
          E a = replace_rec(x.a, offset, f);
          r = S.update(e, a, 0, 0);
          break;
        }
        case T_PROJ: {
          E c = replace_rec(x.c, offset, f);
          r = S.update(e, x.a, x.b, c);
          break;
        }
        case T_APP: {
          E a = replace_rec(x.a, offset, f);
          E b = replace_rec(x.b, offset, f);
          r = S.update(e, a, b, 0);
          break;
        }
        case T_LAM: case T_PI: {
          E a = replace_rec(x.a, offset, f);
          E b = replace_rec(x.b, offset + 1, f);
          r = S.update(e, a, b, 0);
          break;
        }
        case T_LET: {
          E a = replace_rec(x.a, offset, f);
          E b = replace_rec(x.b, offset, f);
          E c = replace_rec(x.c, offset + 1, f);
          r = S.update(e, a, b, c);
          break;
        }
        default: r = e; break;
      }
    }
    K.c_replace.put(key, r);
    return r;
  }
  template <class F> E replace(E e, F&& f) {
    K.c_replace.clear();
    return replace_rec(e, 0, f);
  }

  // Lean's elaborator has four marks for the type of a binder, outParam and its
  // like. Each is defined to be its first argument, and a recursor is made without
  // them: Lean's kernel takes off whatever has the name. But a file can give the
  // name to anything, even to the very type that it declares, and without the mark
  // that type's recursor takes any element of the parameter for one of the type,
  // which proves False. So marks are taken off only where that changes nothing:
  // what is left has to be equal by definition. All of them at once, as Lean does
  // it, or else as many as can be from the outside in.
  E without_mark(E e) {
    if (S.tag(e) != T_APP) return e;
    const E f = S.app_fn(e);
    if (S.tag(f) == T_CONST) {
      const u32 c = S.const_name(f);
      return c == K.marks.outParam || c == K.marks.semiOutParam ? S.app_arg(e) : e;
    }
    if (S.tag(f) != T_APP || S.tag(S.app_fn(f)) != T_CONST) return e;
    const u32 c = S.const_name(S.app_fn(f));
    return c == K.marks.optParam || c == K.marks.autoParam ? S.app_arg(f) : e;
  }
  E consume_type_annotations(E e) {
    E bare = e;
    u32 marks = 0;
    for (E next; (next = without_mark(bare)) != bare; bare = next) marks++;
    if (!marks || is_def_eq(e, bare)) return bare;
    while (marks-- > 1) {
      const E left = without_mark(e);
      if (!is_def_eq(e, left)) break;
      e = left;
    }
    return e;
  }

  // ------------------------------------------------------------------------
  // add_inductive: the checks before anything is built.

  void check_no_loose_bvars(E e) {
    if (S.has_loose_bvars(e)) kfail("loose bound variable in an inductive declaration");
  }

  void check_no_nested_aux(E e) {
    if (any(e, [&](E t) {
          u32 tg = S.tag(t);
          if (tg == T_CONST) return K.S.names.is_prefix_of(K.marks.nested, S.const_name(t));
          if (tg == T_PROJ) return K.S.names.is_prefix_of(K.marks.nested, S.n[t].a);
          return false;
        }))
      kfail("declaration uses the reserved prefix _nested");
  }

  bool is_ind_name(u32 name, u32 ntypes) {
    for (u32 i = 0; i < ntypes; i++)
      if (D.types[i].name == name) return true;
    return false;
  }

  // Every occurrence of a type being declared must be applied to the block's
  // universe levels and to its parameters.
  void uniform_rec(E t, u32 offset, u32 nparams, u32 lvl_list, u32 ntypes) {
    CHECK_STACK();
    bool found;
    u32* slot = K.c_visit.slot(MEMO_KEY(t, offset), &found);
    if (found) return;
    *slot = 1;
    K.tick();
    Node x = S.n[t];
    u32 tg = x.w & 15u;
    E fn = S.get_app_fn(t);
    if (S.tag(fn) == T_CONST && is_ind_name(S.const_name(fn), ntypes)) {
      u32 nargs = S.get_app_num_args(t);
      if (nargs <= nparams) {
        bool ok = nargs == nparams && offset >= nparams && S.n[fn].b == lvl_list;
        E it = t;
        for (u32 i = nparams; ok && i > 0;) {
          --i;
          E a = S.app_arg(it);
          ok = S.tag(a) == T_BVAR && S.n[a].a == offset - 1 - i;
          it = S.app_fn(it);
        }
        if (!ok) kfail("invalid occurrence of a datatype being declared");
        return;
      }
      // over-applied: the parameter application is a subterm and is checked there
    }
    switch (tg) {
      case T_APP:
        uniform_rec(x.a, offset, nparams, lvl_list, ntypes);
        uniform_rec(x.b, offset, nparams, lvl_list, ntypes);
        break;
      case T_LAM: case T_PI:
        uniform_rec(x.a, offset, nparams, lvl_list, ntypes);
        uniform_rec(x.b, offset + 1, nparams, lvl_list, ntypes);
        break;
      case T_LET:
        uniform_rec(x.a, offset, nparams, lvl_list, ntypes);
        uniform_rec(x.b, offset, nparams, lvl_list, ntypes);
        uniform_rec(x.c, offset + 1, nparams, lvl_list, ntypes);
        break;
      case T_PROJ: uniform_rec(x.c, offset, nparams, lvl_list, ntypes); break;
      case T_MDATA: uniform_rec(x.a, offset, nparams, lvl_list, ntypes); break;
      default: break;
    }
  }

  void check_uniform_ind_occs() {
    u32 ntypes = D.types.n;
    // The id of the level list [param l1, ..., param ln] as constants carry it.
    Vec<Lv> lv;
    for (u32 i = 0; i < D.nlp; i++) lv.push(S.lv.param(D.lps[i]));
    E probe = S.mk_const(WK.dontcare, lv.d, lv.n);
    u32 lvl_list = S.n[probe].b;
    for (u32 i = 0; i < ntypes; i++) {
      IT& it = D.types[i];
      for (u32 j = 0; j < it.nc; j++) {
        K.c_visit.clear();
        uniform_rec(D.ctype[it.c0 + j], 0, D.nparams, lvl_list, ntypes);
      }
    }
  }

  // ------------------------------------------------------------------------
  // elim_nested_inductive_fn

  Vec<E> en_params;       // m_params
  Vec<E> aux_expr;        // m_nested_aux: `I Ds` over en_params ...
  Vec<u32> aux_name;      // ... and the auxiliary type that stands for it
  Vec<Lv> lvls;           // the block's parameters as levels
  u32 next_idx = 1;

  u32 mk_unique_name(u32 n) {
    for (;;) {
      u32 r = S.names.append_index_after(n, next_idx);
      next_idx++;
      if (!K.find(r)) return r;
    }
  }

  // The type under its first nparams binders, each opened with a new local.
  E get_params(E type, u32 nparams, Vec<E>& params) {
    for (u32 i = 0; i < nparams; i++) {
      if (S.tag(type) != T_PI) kfail("incorrect number of parameters in an inductive declaration");
      E p = S.new_local(S.bind_ni(type), S.bind_dom(type));
      params.push(p);
      type = S.instantiate1(S.bind_body(type), p);
    }
    return type;
  }

  E replace_params(E e, const Vec<E>& As) {
    return S.instantiate_rev(S.abstract(e, As.d, As.n), en_params.d, en_params.n);
  }

  E instantiate_pi_params(E e, u32 nparams, const E* params) {
    for (u32 i = 0; i < nparams; i++) {
      if (S.tag(e) != T_PI) kfail("invalid nested inductive datatype, ill-formed declaration");
      e = S.bind_body(e);
    }
    return S.instantiate_rev(e, params, nparams);
  }

  bool has_binder(E e) {
    return any(e, [&](E t) {
      u32 tg = S.tag(t);
      return tg == T_LAM || tg == T_PI || tg == T_LET;
    });
  }

  // `I Ds is` with I an inductive type declared earlier and Ds mentioning a
  // type of this block: the type's record, else null.
  const Decl* is_nested_inductive_app(E e) {
    if (S.tag(e) != T_APP) return nullptr;
    E fn = S.get_app_fn(e);
    if (S.tag(fn) != T_CONST) return nullptr;
    const Decl* info = K.find(S.const_name(fn));
    if (!info || info->kind != DK_INDUCT) return nullptr;
    u32 nargs = S.get_app_num_args(e);
    u32 nparams = info->n1;
    if (nparams > nargs) return nullptr;
    bool is_nested = false, loose = false;
    // argument i, counting from the first
    Vec<E> args;
    S.get_app_args(e, args);
    for (u32 i = 0; i < nparams; i++) {
      if (S.has_loose_bvars(args[i])) loose = true;
      u32 ntypes = D.types.n;
      if (any(args[i], [&](E t) { return S.tag(t) == T_CONST && is_ind_name(S.const_name(t), ntypes); }))
        is_nested = true;
    }
    if (!is_nested) return nullptr;
    if (loose) kfail("nested inductive datatype parameters cannot contain local variables");
    return info;
  }

  bool replace_if_nested(const Vec<E>& As, E e, E* out) {
    const Decl* I_val = is_nested_inductive_app(e);
    if (!I_val) return false;
    Vec<E> args;
    E fn = S.get_app_args(e, args);
    u32 I_name = S.const_name(fn);
    Vec<Lv> I_lvls;
    I_lvls.append(S.const_lvls(fn) + 1, S.const_lvls(fn)[0]);
    u32 I_nparams = I_val->n1;
    E IAs = S.mk_app_n(fn, args.d, I_nparams);
    // The parameters are created anew for each constructor: compare over en_params.
    E Iparams = replace_params(IAs, As);
    u32 found = NONE;
    for (u32 i = 0; i < aux_expr.n; i++) {
      // Lean compares with binder names here. Ids do too once names are kept
      // apart; until then a term with binders cannot be told from its renamings.
      if (aux_expr[i] == Iparams) {
        found = aux_name[i];
        break;
      }
    }
    if (found != NONE) {
      // Equal ids say "equal up to binder names" unless names are kept apart.
      // Lean 4.37 compared up to binder names here.
      if (K.format >= 32 && !S.names_matter && has_binder(Iparams)) throw NeedNames{};
      E auxI = S.mk_const(found, lvls.d, lvls.n);
      auxI = S.mk_app_n(auxI, As.d, As.n);
      *out = S.mk_app_n(auxI, args.d + I_nparams, args.n - I_nparams);
      return true;
    }
    E result = NONE;
    // Copy every type of I's own block into this one as an auxiliary type.
    const u32* all = I_val->ext;
    u32 nall = all[0];
    for (u32 a = 0; a < nall; a++) {
      u32 J_name = all[1 + a];
      const Decl* J_info = K.get(J_name);
      if (J_info->kind != DK_INDUCT) kfail("invalid nested inductive datatype, ill-formed declaration");
      if (J_info->nlp != I_lvls.n) kfail("invalid nested inductive datatype, universe level count");
      E J = S.mk_const(J_name, I_lvls.d, I_lvls.n);
      E JAs = S.mk_app_n(J, args.d, I_nparams);
      u32 auxJ_name = mk_unique_name(S.names.concat(K.marks.nested, J_name));
      E auxJ_type = S.instantiate_lparams(K.ci_type(J_info), J_info->lps, I_lvls.d, I_lvls.n);
      auxJ_type = instantiate_pi_params(auxJ_type, I_nparams, args.d);
      auxJ_type = S.mk_binding(false, As.d, As.n, auxJ_type);
      aux_expr.push(replace_params(JAs, As));
      aux_name.push(auxJ_name);
      if (J_name == I_name) {
        E auxI = S.mk_const(auxJ_name, lvls.d, lvls.n);
        auxI = S.mk_app_n(auxI, As.d, As.n);
        result = S.mk_app_n(auxI, args.d + I_nparams, args.n - I_nparams);
      }
      IT nt;
      nt.name = auxJ_name;
      nt.type = auxJ_type;
      nt.c0 = D.cname.n;
      const u32* J_ctors = J_info->ext + 1 + J_info->ext[0];
      nt.nc = J_ctors[0];
      for (u32 c = 0; c < nt.nc; c++) {
        u32 J_cnstr_name = J_ctors[1 + c];
        const Decl* J_cnstr_info = K.get(J_cnstr_name);
        if (J_cnstr_info->nlp != I_lvls.n) kfail("invalid nested inductive datatype, universe level count");
        u32 auxJ_cnstr_name = S.names.replace_prefix(J_cnstr_name, J_name, auxJ_name);
        // The type still mentions J; it is rewritten when this type is processed.
        E ty = S.instantiate_lparams(K.ci_type(J_cnstr_info), J_cnstr_info->lps, I_lvls.d, I_lvls.n);
        ty = instantiate_pi_params(ty, I_nparams, args.d);
        ty = S.mk_binding(false, As.d, As.n, ty);
        D.cname.push(auxJ_cnstr_name);
        D.ctype.push(ty);
      }
      // A nested structure keeps its projections but not eta; impredicativity
      // and large elimination follow the block being declared.
      nt.impred = D.types[0].impred;
      nt.is_k = (J_info->flags & IF_K) != 0;
      nt.projs = (J_info->flags & IF_PROJECTIONS) != 0;
      nt.eta = false;
      nt.large = D.types[0].large;
      D.types.push(nt);
    }
    if (result == NONE) kfail("invalid nested inductive datatype, ill-formed declaration");
    *out = result;
    return true;
  }

  void elim_nested() {
    if (D.types.n == 0) kfail("empty inductive declaration");
    for (u32 i = 0; i < D.nlp; i++) lvls.push(S.lv.param(D.lps[i]));
    get_params(D.types[0].type, D.nparams, en_params);
    for (u32 qhead = 0; qhead < D.types.n; qhead++) {
      u32 nc = D.types[qhead].nc;
      for (u32 j = 0; j < nc; j++) {
        Vec<E> As;
        E t = get_params(D.ctype[D.types[qhead].c0 + j], D.nparams, As);
        t = replace(t, [&](E e, u32, E* out) { return replace_if_nested(As, e, out); });
        t = S.mk_binding(false, As.d, As.n, t);
        D.ctype[D.types[qhead].c0 + j] = t;
      }
    }
  }

  // ------------------------------------------------------------------------
  // add_inductive_fn

  bool classic = false;    // export format 3.1: the rules of Lean 4.37
  u32 nnested = 0;
  Vec<u32> nindices;
  Lv result_level = 0;
  bool is_not_zero = false, impred = false, large_elim = false, K_target = false;
  Vec<E> params;
  Vec<E> ind_cnsts;
  Vec<u8> has_projs, has_eta;
  Lv elim_level = 0;
  struct RecInfo {
    E C;
    E major;
    u32 i0, ni;   // indices, in idx_flat
    u32 m0, nm;   // minor premises, in minor_flat
  };
  Vec<RecInfo> rec_infos;
  Vec<E> idx_flat, minor_flat;

  E mk_local_decl(u32 name, E type, u32 info = 0) {
    return S.new_local(name | (info << 30), consume_type_annotations(type));
  }
  E mk_local_decl_for(E t) {
    return S.new_local(S.bind_ni(t), consume_type_annotations(S.bind_dom(t)));
  }
  // Each of these makes a fresh type checker in Lean.
  E whnf(E t) {
    K.new_tc();
    return K.whnf(t);
  }
  E infer_type(E t) {
    K.new_tc();
    return K.infer(t);
  }
  bool is_def_eq(E a, E b) {
    K.new_tc();
    return K.is_def_eq(a, b);
  }
  E mk_pi(const Vec<E>& fv, E e) { return S.mk_binding(false, fv.d, fv.n, e); }
  E mk_pi(const E* fv, u32 n, E e) { return S.mk_binding(false, fv, n, e); }
  E mk_lambda(const Vec<E>& fv, E e) { return S.mk_binding(true, fv.d, fv.n, e); }
  E mk_lambda(const E* fv, u32 n, E e) { return S.mk_binding(true, fv, n, e); }
  E mk_app(E f, const Vec<E>& a) { return S.mk_app_n(f, a.d, a.n); }
  u32 mk_rec_name(u32 I) { return S.names.str(I, "rec"); }
  E get_param_type(u32 i) { return S.local(params[i]).type; }

  Decl* new_decl() {
    Decl* d = S.arena.make<Decl>();
    memset((void*)d, 0, sizeof(Decl));
    d->task = LOCAL_TASK;
    d->value = NONE;
    d->safety = SAFE;
    return d;
  }

  void check_inductive_types() {
    bool first = true;
    for (u32 ti = 0; ti < D.types.n; ti++) {
      E type = D.types[ti].type;
      K.check_name(D.types[ti].name);
      K.check_name(mk_rec_name(D.types[ti].name));
      K.new_tc();
      if (K.typed < 1 || ti >= D.types.n - nnested) K.check(type, D.lps, D.nlp);
      nindices.push(0);
      u32 i = 0;
      type = whnf(type);
      while (S.tag(type) == T_PI) {
        if (i < D.nparams) {
          if (first) {
            E param = mk_local_decl_for(type);
            params.push(param);
            type = S.instantiate1(S.bind_body(type), param);
          } else {
            if (!is_def_eq(S.bind_dom(type), get_param_type(i)))
              kfail("parameters of all inductive datatypes must match");
            type = S.instantiate1(S.bind_body(type), params[i]);
          }
          i++;
        } else {
          E local = mk_local_decl_for(type);
          type = S.instantiate1(S.bind_body(type), local);
          nindices.back()++;
        }
        type = whnf(type);
      }
      if (i != D.nparams) kfail("number of parameters mismatch in inductive datatype declaration");
      K.new_tc();
      type = K.ensure_sort(type);
      if (first) {
        result_level = S.sort_level(type);
        is_not_zero = S.lv.is_not_zero(result_level);
        if (classic) {
          // Lean 4.37 has no tags: an inductive predicate takes fields of any universe.
          impred = S.lv.normalizes_to_zero(result_level);
        } else {
          large_elim = D.types[ti].large;
          impred = D.types[ti].impred;
          if (impred && !S.lv.normalizes_to_zero(result_level))
            kfail("inductive datatype marked as impredicative must always live in Prop");
        }
      } else {
        if (!S.lv.is_equiv(S.sort_level(type), result_level))
          kfail("mutually defined inductive types must live in the same universe");
        if (!classic) {
          if (D.types[ti].impred != impred)
            kfail("mutually defined inductive types must all have the same impredicativity tag");
          if (D.types[ti].large != large_elim)
            kfail("mutually defined inductive types must all have the same large elimination tag");
        }
      }
      ind_cnsts.push(S.mk_const(D.types[ti].name, lvls.d, lvls.n));
      first = false;
    }
  }

  bool is_ind_occ(E e) {
    if (S.tag(e) != T_CONST) return false;
    for (u32 i = 0; i < ind_cnsts.n; i++)
      if (S.const_name(ind_cnsts[i]) == S.const_name(e)) return true;
    return false;
  }
  bool has_ind_occ(E t) {
    return any(t, [&](E e) { return is_ind_occ(e); });
  }

  bool is_rec() {
    for (u32 ti = 0; ti < D.types.n; ti++) {
      for (u32 j = 0; j < D.types[ti].nc; j++) {
        E t = D.ctype[D.types[ti].c0 + j];
        while (S.tag(t) == T_PI) {
          if (has_ind_occ(S.bind_dom(t))) return true;
          t = S.bind_body(t);
        }
      }
    }
    return false;
  }

  bool is_valid_ind_app(E t, u32 i) {
    Vec<E> args;
    E I = S.get_app_args(t, args);
    if (!S.eq(I, ind_cnsts[i]) || args.n != D.nparams + nindices[i]) return false;
    for (u32 j = 0; j < D.nparams; j++)
      if (!S.eq(params[j], args[j])) return false;
    // An index that mentions a type being declared is unsound in general.
    for (u32 j = D.nparams; j < args.n; j++)
      if (has_ind_occ(args[j])) return false;
    return true;
  }
  u32 is_valid_ind_app(E t) {
    for (u32 i = 0; i < D.types.n; i++)
      if (is_valid_ind_app(t, i)) return i;
    return NONE;
  }

  u32 is_rec_argument(E t) {
    t = whnf(t);
    while (S.tag(t) == T_PI) {
      E local = mk_local_decl_for(t);
      t = whnf(S.instantiate1(S.bind_body(t), local));
    }
    return is_valid_ind_app(t);
  }

  void check_positivity(E t) {
    CHECK_STACK();
    t = whnf(t);
    if (!has_ind_occ(t)) {
      // nonrecursive argument
    } else if (S.tag(t) == T_PI) {
      if (has_ind_occ(S.bind_dom(t))) kfail("non positive occurrence of the datatypes being declared");
      E local = mk_local_decl_for(t);
      check_positivity(S.instantiate1(S.bind_body(t), local));
    } else if (is_valid_ind_app(t) != NONE) {
      // recursive argument
    } else {
      kfail("non valid occurrence of the datatypes being declared");
    }
  }

  void check_constructors() {
    // The types are axioms here: nothing may rely on their being inductive yet.
    Overlay* saved = K.env;
    K.ov_tmp.copy_from(*saved);
    K.env = &K.ov_tmp;
    for (u32 ti = 0; ti < D.types.n; ti++) {
      K.check_name(D.types[ti].name);
      Decl* d = new_decl();
      d->name = D.types[ti].name;
      d->kind = DK_AXIOM;
      d->type = D.types[ti].type;
      d->nlp = D.nlp;
      d->lps = D.lps;
      K.env->add(d);
    }
    for (u32 idx = 0; idx < D.types.n; idx++) {
      for (u32 j = 0; j < D.types[idx].nc; j++) {
        u32 n = D.cname[D.types[idx].c0 + j];
        for (u32 k = 0; k < j; k++)
          if (D.cname[D.types[idx].c0 + k] == n) kfail("duplicate constructor name");
        E t = D.ctype[D.types[idx].c0 + j];
        K.check_name(n);
        K.new_tc();
        if (K.typed < 2 || nnested) K.check(t, D.lps, D.nlp);
        u32 i = 0;
        while (S.tag(t) == T_PI) {
          if (i < D.nparams) {
            if (!is_def_eq(S.bind_dom(t), get_param_type(i)))
              kfail("constructor argument does not match inductive datatype parameters");
            t = S.instantiate1(S.bind_body(t), params[i]);
          } else {
            K.new_tc();
            E s = K.ensure_type(S.bind_dom(t));
            // ok if the type is impredicative or the level fits the datatype's
            if (!(impred || S.lv.geq(result_level, S.sort_level(s))))
              kfail("universe level of a constructor argument is too big for the inductive datatype");
            check_positivity(S.bind_dom(t));
            E local = mk_local_decl_for(t);
            t = S.instantiate1(S.bind_body(t), local);
          }
          i++;
        }
        if (!is_valid_ind_app(t, idx)) kfail("invalid return type for a constructor");
      }
    }
    K.env = saved;
  }

  // Lean 4.37: a type T is reflexive when a constructor takes a function
  // into a type of the block.
  bool is_reflexive() {
    for (u32 ti = 0; ti < D.types.n; ti++) {
      for (u32 j = 0; j < D.types[ti].nc; j++) {
        E t = D.ctype[D.types[ti].c0 + j];
        while (S.tag(t) == T_PI) {
          E arg_type = S.bind_dom(t);
          if (S.tag(arg_type) == T_PI && has_ind_occ(arg_type)) return true;
          E local = mk_local_decl_for(t);
          t = S.instantiate1(S.bind_body(t), local);
        }
      }
    }
    return false;
  }

  // Lean 4.37: does the recursor eliminate into Prop only?
  bool elim_only_at_universe_zero() {
    if (is_not_zero) return false;      // never a proposition
    if (D.types.n > 1) return true;     // mutual predicates
    u32 num_intros = D.types[0].nc;
    if (num_intros > 1) return true;
    if (num_intros == 0) return false;
    // One constructor: each field is a proof, or appears in the result type.
    E type = D.ctype[D.types[0].c0];
    u32 i = 0;
    Vec<E> to_check;
    while (S.tag(type) == T_PI) {
      E fvar = mk_local_decl_for(type);
      if (i >= D.nparams) {
        K.new_tc();
        E srt = K.ensure_type(S.bind_dom(type));
        if (!S.lv.normalizes_to_zero(S.sort_level(srt))) to_check.push(fvar);
      }
      type = S.instantiate1(S.bind_body(type), fvar);
      i++;
    }
    Vec<E> result_args;
    S.get_app_args(type, result_args);
    for (u32 k = 0; k < to_check.n; k++) {
      bool found = false;
      for (u32 m = 0; m < result_args.n; m++)
        if (S.eq(result_args[m], to_check[k])) found = true;
      if (!found) return true;
    }
    return false;
  }

  void init_projs_eta() {
    if (classic) {
      // Lean 4.37 decides these where they are used: a projection needs one
      // constructor, eta a non-recursive structure without indices.
      bool rec = is_rec();
      for (u32 idx = 0; idx < D.types.n; idx++) {
        has_projs.push(D.types[idx].nc == 1);
        has_eta.push(D.types[idx].nc == 1 && nindices[idx] == 0 && !rec);
      }
      return;
    }
    for (u32 idx = 0; idx < D.types.n; idx++) {
      IT& it = D.types[idx];
      if (!it.projs) {
        if (it.eta) kfail("type cannot have eta with no projections");
        has_projs.push(0);
        has_eta.push(0);
        continue;
      }
      if (it.nc != 1) kfail("type cannot have projections: it doesn't have exactly one constructor");
      if (nindices[idx] != 0) kfail("types cannot have projections: it has indices");
      if (impred) kfail("impredicative types cannot have projections");
      has_projs.push(1);
      if (it.eta) {
        if (is_rec()) kfail("recursive types cannot be eta-expandable");
        has_eta.push(1);
      } else {
        has_eta.push(0);
      }
    }
  }

  void init_K_target() {
    if (classic) {
      // One type, a predicate, one constructor, no fields.
      K_target = D.types.n == 1 && S.lv.normalizes_to_zero(result_level) && D.types[0].nc == 1;
      if (!K_target) return;
      E it = D.ctype[D.types[0].c0];
      u32 i = 0;
      while (S.tag(it) == T_PI) {
        if (i < D.nparams) {
          it = S.bind_body(it);
        } else {
          K_target = false;
          break;
        }
        i++;
      }
      return;
    }
    K_target = D.types[0].is_k;
    if (!K_target) {
      for (u32 i = 1; i < D.types.n; i++)
        if (D.types[i].is_k) kfail("type is incorrectly marked as K-like: flags differ in the block");
      return;
    }
    if (D.types.n != 1) kfail("type is incorrectly marked as K-like: mutual types cannot be K-like");
    if (!S.lv.normalizes_to_zero(result_level))
      kfail("type is incorrectly marked as K-like: it doesn't always live in Prop");
    if (D.types[0].nc != 1) kfail("type is incorrectly marked as K-like: it does not have exactly 1 constructor");
    E it = D.ctype[D.types[0].c0];
    u32 i = 0;
    while (S.tag(it) == T_PI) {
      if (i < D.nparams) it = S.bind_body(it);
      else kfail("type is incorrectly marked as K-like: its constructor has arguments");
      i++;
    }
  }

  void check_large_elim() {
    if (!large_elim) return;
    if (impred) kfail("large elimination: impredicative types only eliminate to Prop");
    if (is_not_zero) return;   // never in Prop: not an inductive predicate
    if (D.types.n > 1) kfail("large elimination: mutually recursive inductive predicates only eliminate to Prop");
    u32 num_intros = D.types[0].nc;
    if (num_intros == 0) return;   // an empty predicate eliminates anywhere
    if (num_intros == 1) {
      if (has_eta[0] || K_target) return;
      kfail("large elimination: one constructor, but neither K-like nor eta-expandable");
    }
    kfail("large elimination: it can live in Prop but has more than one constructor");
  }

  void init_elim_level() {
    if (!large_elim) {
      elim_level = S.lv.zero;
      return;
    }
    u32 u = WK.u;
    u64 i = 1;
    for (;;) {
      bool used = false;
      for (u32 k = 0; k < D.nlp; k++)
        if (D.lps[k] == u) used = true;
      if (!used) break;
      u = S.names.append_index_after(WK.u, i);
      i++;
    }
    elim_level = S.lv.param(u);
  }

  const u32* all_names() {
    u32* a = S.arena.make<u32>(D.types.n + 1);
    for (u32 i = 0; i < D.types.n; i++) a[i] = D.types[i].name;
    return a;
  }

  void declare_inductive_types() {
    bool rec = is_rec();
    bool reflexive = classic && is_reflexive();
    for (u32 idx = 0; idx < D.types.n; idx++) {
      IT& it = D.types[idx];
      K.check_name(it.name);
      Decl* d = new_decl();
      d->name = it.name;
      d->kind = DK_INDUCT;
      d->type = it.type;
      d->nlp = D.nlp;
      d->lps = D.lps;
      d->n1 = D.nparams;
      d->n2 = nindices[idx];
      d->n3 = nnested;
      d->flags = (rec ? IF_REC : 0) | (impred ? IF_IMPREDICATIVE : 0) | (K_target ? IF_K : 0) |
                 (has_projs[idx] ? IF_PROJECTIONS : 0) | (has_eta[idx] ? IF_ETA : 0) |
                 (large_elim ? IF_LARGE_ELIM : 0) | (reflexive ? IF_REFLEXIVE : 0);
      u32* ext = S.arena.make<u32>(D.types.n + it.nc + 2);
      ext[0] = D.types.n;
      for (u32 i = 0; i < D.types.n; i++) ext[1 + i] = D.types[i].name;
      ext[1 + D.types.n] = it.nc;
      for (u32 j = 0; j < it.nc; j++) ext[2 + D.types.n + j] = D.cname[it.c0 + j];
      d->ext = ext;
      K.env->add(d);
    }
  }

  void declare_constructors() {
    for (u32 idx = 0; idx < D.types.n; idx++) {
      IT& it = D.types[idx];
      for (u32 cidx = 0; cidx < it.nc; cidx++) {
        u32 n = D.cname[it.c0 + cidx];
        E t = D.ctype[it.c0 + cidx];
        u32 arity = 0;
        E w = t;
        while (S.tag(w) == T_PI) {
          w = S.bind_body(w);
          arity++;
        }
        if (arity < D.nparams) kfail("constructor has fewer arguments than parameters");
        K.check_name(n);
        Decl* d = new_decl();
        d->name = n;
        d->kind = DK_CTOR;
        d->type = t;
        d->nlp = D.nlp;
        d->lps = D.lps;
        d->n1 = it.name;
        d->n2 = cidx;
        d->n3 = D.nparams;
        d->n4 = arity - D.nparams;
        K.env->add(d);
      }
    }
  }

  // `t` is `I As is` for a type I of the block: its number; the indices go to `indices`.
  u32 get_I_indices(E t, Vec<E>& indices) {
    u32 r = is_valid_ind_app(t);
    if (r == NONE) kfail("ill-formed inductive datatype");
    Vec<E> all_args;
    S.get_app_args(t, all_args);
    for (u32 i = D.nparams; i < all_args.n; i++) indices.push(all_args[i]);
    return r;
  }

  void mk_rec_infos() {
    for (u32 d_idx = 0; d_idx < D.types.n; d_idx++) {
      RecInfo info;
      E t = D.types[d_idx].type;
      u32 i = 0;
      Vec<E> indices;
      t = whnf(t);
      while (S.tag(t) == T_PI) {
        if (i < D.nparams) {
          t = S.instantiate1(S.bind_body(t), params[i]);
        } else {
          E idx = mk_local_decl_for(t);
          indices.push(idx);
          t = S.instantiate1(S.bind_body(t), idx);
        }
        i++;
        t = whnf(t);
      }
      info.major = mk_local_decl(WK.t, mk_app(mk_app(ind_cnsts[d_idx], params), indices));
      E C_ty = S.mk_sort(elim_level);
      C_ty = mk_pi(&info.major, 1, C_ty);
      C_ty = mk_pi(indices, C_ty);
      u32 C_name = WK.motive;
      if (D.types.n > 1) C_name = S.names.append_index_after(WK.motive, d_idx + 1);
      info.C = mk_local_decl(C_name, C_ty);
      info.i0 = idx_flat.n;
      info.ni = indices.n;
      idx_flat.append(indices.d, indices.n);
      info.m0 = info.nm = 0;
      rec_infos.push(info);
    }
    for (u32 d_idx = 0; d_idx < D.types.n; d_idx++) {
      IT& it = D.types[d_idx];
      rec_infos[d_idx].m0 = minor_flat.n;
      for (u32 j = 0; j < it.nc; j++) {
        Vec<E> b_u, u, v;
        u32 cnstr_name = D.cname[it.c0 + j];
        E t = D.ctype[it.c0 + j];
        u32 i = 0;
        while (S.tag(t) == T_PI) {
          if (i < D.nparams) {
            t = S.instantiate1(S.bind_body(t), params[i]);
          } else {
            E l = mk_local_decl_for(t);
            b_u.push(l);
            if (is_rec_argument(S.bind_dom(t)) != NONE) u.push(l);
            t = S.instantiate1(S.bind_body(t), l);
          }
          i++;
        }
        Vec<E> it_indices;
        u32 it_idx = get_I_indices(t, it_indices);
        E C_app = mk_app(rec_infos[it_idx].C, it_indices);
        E intro_app = mk_app(mk_app(S.mk_const(cnstr_name, lvls.d, lvls.n), params), b_u);
        C_app = S.mk_app(C_app, intro_app);
        for (u32 k = 0; k < u.n; k++) {
          E u_i = u[k];
          E u_i_ty = whnf(infer_type(u_i));
          Vec<E> xs;
          while (S.tag(u_i_ty) == T_PI) {
            E x = mk_local_decl_for(u_i_ty);
            xs.push(x);
            u_i_ty = whnf(S.instantiate1(S.bind_body(u_i_ty), x));
          }
          Vec<E> ind2;
          u32 idx2 = get_I_indices(u_i_ty, ind2);
          E C_app2 = mk_app(rec_infos[idx2].C, ind2);
          E u_app = mk_app(u_i, xs);
          C_app2 = S.mk_app(C_app2, u_app);
          E v_i_ty = mk_pi(xs, C_app2);
          u32 uname = S.local(u_i).name_info & 0x3FFFFFFFu;
          E v_i = mk_local_decl(S.names.append_after(uname, "_ih"), v_i_ty);
          v.push(v_i);
        }
        E minor_ty = mk_pi(b_u, mk_pi(v, C_app));
        u32 minor_name = S.names.replace_prefix(cnstr_name, it.name, 0);
        E minor = mk_local_decl(minor_name, minor_ty);
        minor_flat.push(minor);
      }
      rec_infos[d_idx].nm = minor_flat.n - rec_infos[d_idx].m0;
    }
  }

  bool elim_is_param() { return S.lv.kind(elim_level) == L_PARAM; }

  void rec_levels(Vec<Lv>& out) {
    if (elim_is_param()) out.push(elim_level);
    out.append(lvls.d, lvls.n);
  }
  const u32* rec_lparams(u32* n) {
    if (!elim_is_param()) {
      *n = D.nlp;
      return D.lps;
    }
    u32* a = S.arena.make<u32>(D.nlp + 1);
    a[0] = S.lv.v[elim_level].a;
    for (u32 i = 0; i < D.nlp; i++) a[1 + i] = D.lps[i];
    *n = D.nlp + 1;
    return a;
  }

  // Appends (ctor, nfields, rhs) for each constructor of type d_idx. All
  // recursors and rules begin with the same binders: parameters, motives and
  // minor premises.
  void mk_rec_rules(u32 d_idx, RStore::Binders& first, const Vec<E>& minors, u32& minor_idx, Vec<u32>& rules) {
    if (!classic && !large_elim) return;
    Vec<Lv> rl;
    rec_levels(rl);
    Vec<E> rec_first;     // the recursors of all types with these as arguments
    rec_first.resize_zero(D.types.n);
    IT& it = D.types[d_idx];
    for (u32 j = 0; j < it.nc; j++) {
      Vec<E> b_u, u;
      E t = D.ctype[it.c0 + j];
      u32 i = 0;
      while (S.tag(t) == T_PI) {
        if (i < D.nparams) {
          t = S.instantiate1(S.bind_body(t), params[i]);
        } else {
          E l = mk_local_decl_for(t);
          b_u.push(l);
          if (is_rec_argument(S.bind_dom(t)) != NONE) u.push(l);
          t = S.instantiate1(S.bind_body(t), l);
        }
        i++;
      }
      Vec<E> v;
      for (u32 k = 0; k < u.n; k++) {
        E u_i = u[k];
        E u_i_ty = whnf(infer_type(u_i));
        Vec<E> xs;
        while (S.tag(u_i_ty) == T_PI) {
          E x = mk_local_decl_for(u_i_ty);
          xs.push(x);
          u_i_ty = whnf(S.instantiate1(S.bind_body(u_i_ty), x));
        }
        Vec<E> it_indices;
        u32 it_idx = get_I_indices(u_i_ty, it_indices);
        E& rec_pre = rec_first[it_idx];
        if (!rec_pre) rec_pre = mk_app(S.mk_const(mk_rec_name(D.types[it_idx].name), rl.d, rl.n), first.fv);
        E rec_app = S.mk_app(mk_app(rec_pre, it_indices), mk_app(u_i, xs));
        v.push(mk_lambda(xs, rec_app));
      }
      E e_app = mk_app(mk_app(minors[minor_idx], b_u), v);
      E comp_rhs = S.mk_binding(true, first, b_u.d, b_u.n, e_app);
      rules.push(D.cname[it.c0 + j]);
      rules.push(b_u.n);
      rules.push(comp_rhs);
      minor_idx++;
    }
  }

  void collect(Vec<E>& Cs, Vec<E>& minors) {
    for (u32 i = 0; i < D.types.n; i++) Cs.push(rec_infos[i].C);
    for (u32 i = 0; i < D.types.n; i++) minors.append(minor_flat.d + rec_infos[i].m0, rec_infos[i].nm);
  }

  void declare_recursors() {
    Vec<E> Cs, minors;
    collect(Cs, minors);
    u32 nminors = minors.n, nmotives = Cs.n;
    u32 minor_idx = 0;
    RStore::Binders first;
    first.fv.append(params.d, params.n);
    first.fv.append(Cs.d, Cs.n);
    first.fv.append(minors.d, minors.n);
    S.share_binders(first);
    for (u32 d_idx = 0; d_idx < D.types.n; d_idx++) {
      RecInfo info = rec_infos[d_idx];
      E C_app = S.mk_app(S.mk_app_n(info.C, idx_flat.d + info.i0, info.ni), info.major);
      Vec<E> last;
      last.append(idx_flat.d + info.i0, info.ni);
      last.push(info.major);
      E rec_ty = S.mk_binding(false, first, last.d, last.n, C_app);
      // infer_implicit changes binder annotations only, which no comparison reads.
      Vec<u32> rules;
      mk_rec_rules(d_idx, first, minors, minor_idx, rules);
      u32 rec_name = mk_rec_name(D.types[d_idx].name);
      K.check_name(rec_name);
      Decl* d = new_decl();
      d->name = rec_name;
      d->kind = DK_REC;
      d->type = rec_ty;
      d->lps = rec_lparams(&d->nlp);
      d->n1 = D.nparams;
      d->n2 = nindices[d_idx];
      d->n3 = nmotives;
      d->n4 = nminors;
      d->flags = K_target ? RF_K : 0;
      u32* ext = S.arena.make<u32>(D.types.n + rules.n + 2);
      ext[0] = D.types.n;
      for (u32 i = 0; i < D.types.n; i++) ext[1 + i] = D.types[i].name;
      ext[1 + D.types.n] = rules.n / 3;
      for (u32 i = 0; i < rules.n; i++) ext[2 + D.types.n + i] = rules[i];
      d->ext = ext;
      K.env->add(d);
    }
  }

  // Does the file state this recursor, and is what it states well typed? Then
  // so is the one made here, or else the comparison rejects the file.
  bool typed_recursor(u32 name) {
    const Decl* st = K.typed >= 3 ? stored_decl(name) : nullptr;
    return st && st->kind == DK_REC && st->task == K.cur_task;
  }

  // The generated recursors are checked again: each type is well typed and
  // each computation rule keeps the type.
  void check_recursors() {
    Vec<E> Cs, minors;
    collect(Cs, minors);
    Vec<Lv> rl;
    rec_levels(rl);
    for (u32 d_idx = 0; d_idx < D.types.n; d_idx++) {
      u32 rec_name = mk_rec_name(D.types[d_idx].name);
      const Decl* rec_ci = K.get(rec_name);
      K.new_tc();
      if (nnested || !typed_recursor(rec_name)) K.check(K.ci_type(rec_ci), rec_ci->lps, rec_ci->nlp);
      E rec_pre = mk_app(mk_app(mk_app(S.mk_const(rec_name, rl.d, rl.n), params), Cs), minors);
      IT& it = D.types[d_idx];
      for (u32 j = 0; j < it.nc; j++) {
        Vec<E> b_u;
        E t = D.ctype[it.c0 + j];
        u32 i = 0;
        while (S.tag(t) == T_PI) {
          if (i < D.nparams) {
            t = S.instantiate1(S.bind_body(t), params[i]);
          } else {
            E l = mk_local_decl_for(t);
            b_u.push(l);
            t = S.instantiate1(S.bind_body(t), l);
          }
          i++;
        }
        Vec<E> it_indices;
        get_I_indices(t, it_indices);
        E intro_app = mk_app(mk_app(S.mk_const(D.cname[it.c0 + j], lvls.d, lvls.n), params), b_u);
        E lhs = S.mk_app(mk_app(rec_pre, it_indices), intro_app);
        K.new_tc();
        E expected = K.infer(lhs);
        E reduct = K.whnf(lhs);
        E actual = K.infer(reduct);
        if (!K.is_def_eq(actual, expected)) {
          if (g_trace) {
            dbg_term(S, "lhs", lhs);
            dbg_term(S, "expected", expected);
            dbg_term(S, "reduct", reduct);
            dbg_term(S, "actual", actual);
            dbg_term(S, "rec type", K.ci_type(rec_ci));
          }
          kfail("generated recursor computation rule is not type-preserving");
        }
      }
    }
  }

  void add_inductive_fn() {
    for (u32 i = 0; i < D.nlp; i++)
      for (u32 j = i + 1; j < D.nlp; j++)
        if (D.lps[i] == D.lps[j]) kfail("duplicate universe level parameter");
    check_inductive_types();
    init_projs_eta();
    if (classic) {
      // Lean 4.37 works the elimination universe and K out for itself, once
      // the types and constructors are declared.
      check_constructors();
      declare_inductive_types();
      declare_constructors();
      large_elim = !elim_only_at_universe_zero();
      init_elim_level();
      init_K_target();
    } else {
      init_K_target();
      check_large_elim();
      init_elim_level();
      check_constructors();
      declare_inductive_types();
      declare_constructors();
    }
    mk_rec_infos();
    declare_recursors();
    check_recursors();
  }

  // ------------------------------------------------------------------------
  // Restoring the nested occurrences.

  // The nested occurrence an auxiliary type stands for, or NONE.
  E aux2nested(u32 name) {
    for (u32 i = 0; i < aux_name.n; i++)
      if (aux_name[i] == name) return aux_expr[i];
    return NONE;
  }

  // If c is a constructor of an auxiliary type: the occurrence and that type.
  // (Auxiliary types exist in the block's own environment only.)
  bool nested_if_aux_constructor(Overlay& aux_env, u32 c, E* nested, u32* auxI) {
    const Decl* info = aux_env.find(c);
    if (!info || info->kind != DK_CTOR) return false;
    E n = aux2nested(info->n1);
    if (n == NONE) return false;
    *nested = n;
    *auxI = info->n1;
    return true;
  }

  u32 restore_constructor_name(Overlay& aux_env, u32 cnstr_name) {
    E nested;
    u32 auxI;
    if (!nested_if_aux_constructor(aux_env, cnstr_name, &nested, &auxI))
      kfail("failed to restore nested inductive types: not a constructor of an auxiliary type");
    E I = S.get_app_fn(nested);
    if (S.tag(I) != T_CONST) kfail("failed to restore nested inductive types");
    return S.names.replace_prefix(cnstr_name, auxI, S.const_name(I));
  }

  E restore_nested(E e, Overlay& aux_env, const Vec<u32>* rec_from, const Vec<u32>* rec_to) {
    Vec<E> As;
    bool pi = S.tag(e) == T_PI;
    for (u32 i = 0; i < en_params.n; i++) {
      if (S.tag(e) != T_PI && S.tag(e) != T_LAM)
        kfail("failed to restore nested inductive types, fewer binders than parameters");
      E a = S.new_local(S.bind_ni(e), S.bind_dom(e));
      As.push(a);
      e = S.instantiate1(S.bind_body(e), a);
    }
    e = replace(e, [&](E t, u32, E* out) {
      if (S.tag(t) == T_CONST && rec_from) {
        for (u32 i = 0; i < rec_from->n; i++) {
          if ((*rec_from)[i] == S.const_name(t)) {
            *out = S.mk_const((*rec_to)[i], S.const_lvls(t) + 1, S.const_lvls(t)[0]);
            return true;
          }
        }
      }
      E fn = S.get_app_fn(t);
      if (S.tag(fn) != T_CONST) return false;
      E nested = aux2nested(S.const_name(fn));
      if (nested != NONE) {
        Vec<E> args;
        S.get_app_args(t, args);
        if (args.n < en_params.n)
          kfail("failed to restore nested inductive types, auxiliary type is not applied to all parameters");
        E new_t = S.instantiate_rev(S.abstract(nested, en_params.d, en_params.n), As.d, As.n);
        *out = S.mk_app_n(new_t, args.d + en_params.n, args.n - en_params.n);
        return true;
      }
      u32 auxI;
      if (nested_if_aux_constructor(aux_env, S.const_name(fn), &nested, &auxI)) {
        Vec<E> args;
        S.get_app_args(t, args);
        if (args.n < en_params.n)
          kfail("failed to restore nested inductive types, auxiliary constructor is not applied to all parameters");
        E new_nested = S.instantiate_rev(S.abstract(nested, en_params.d, en_params.n), As.d, As.n);
        Vec<E> I_args;
        E I = S.get_app_args(new_nested, I_args);
        if (S.tag(I) != T_CONST) kfail("failed to restore nested inductive types");
        u32 new_fn_name = S.names.replace_prefix(S.const_name(fn), auxI, S.const_name(I));
        E new_fn = S.mk_const(new_fn_name, S.const_lvls(I) + 1, S.const_lvls(I)[0]);
        *out = S.mk_app_n(mk_app(new_fn, I_args), args.d + en_params.n, args.n - en_params.n);
        return true;
      }
      return false;
    });
    return pi ? mk_pi(As, e) : mk_lambda(As, e);
  }

  // ------------------------------------------------------------------------
  // environment::add_inductive. On return K.env holds the block's constants.

  void run() {
    S.lv.exact = true;
    u32 orig_ntypes = D.types.n;
    Vec<u32> orig_names;
    for (u32 i = 0; i < orig_ntypes; i++) orig_names.push(D.types[i].name);
    for (u32 i = 0; i < orig_ntypes; i++) {
      IT& it = D.types[i];
      check_no_loose_bvars(it.type);
      check_no_nested_aux(it.type);
      for (u32 j = 0; j < it.nc; j++) {
        check_no_loose_bvars(D.ctype[it.c0 + j]);
        check_no_nested_aux(D.ctype[it.c0 + j]);
      }
    }
    check_uniform_ind_occs();
    elim_nested();
    nnested = aux_name.n;
    K.env = &K.ov_main;
    add_inductive_fn();
    if (!nnested) return;

    // Restore nested inductives.
    Overlay& aux_env = K.ov_main;
    Overlay& new_env = K.ov_new;
    new_env.clear();
    u32 main_name = orig_names[0];
    const Decl* main_info = aux_env.find(main_name);
    const u32* aux_all = main_info->ext;   // every type of the auxiliary block
    Vec<u32> old_rec_names, new_names;
    {
      u64 next = 1;
      for (u32 i = orig_ntypes; i < aux_all[0]; i++) {
        old_rec_names.push(mk_rec_name(aux_all[1 + i]));
        u32 nn = S.names.append_index_after(mk_rec_name(main_name), next);
        next++;
        new_names.push(nn);
        // The record that states this recursor is being defined here.
        const u32 di = nn < G.nnames ? G.decl_at(nn) : NONE;
        if (di != NONE && G.decls[di].kind == DK_REC) K.hidden.put(nn, 1);
      }
    }
    u32* all_ind = S.arena.make<u32>(orig_ntypes + 1);
    for (u32 i = 0; i < orig_ntypes; i++) all_ind[i] = orig_names[i];
    Vec<u32> new_rec_names;

    K.env = &new_env;
    auto process_rec = [&](u32 rec_name) {
      u32 new_rec_name = rec_name;
      for (u32 i = 0; i < old_rec_names.n; i++)
        if (old_rec_names[i] == rec_name) new_rec_name = new_names[i];
      const Decl* rec_info = aux_env.find(rec_name);
      if (!rec_info || rec_info->kind != DK_REC) kfail("failed to restore nested inductive types");
      E new_rec_type = restore_nested(rec_info->type, aux_env, &old_rec_names, &new_names);
      const u32* rules = rec_info->ext + 1 + rec_info->ext[0];
      u32 nrules = rules[0];
      u32* ext = S.arena.make<u32>(orig_ntypes + 3 * nrules + 2);
      ext[0] = orig_ntypes;
      for (u32 i = 0; i < orig_ntypes; i++) ext[1 + i] = orig_names[i];
      ext[1 + orig_ntypes] = nrules;
      for (u32 r = 0; r < nrules; r++) {
        E new_rhs = restore_nested(rules[1 + 3 * r + 2], aux_env, &old_rec_names, &new_names);
        u32 cnstr_name = rules[1 + 3 * r];
        u32 new_cnstr_name = cnstr_name;
        if (new_rec_name != rec_name) new_cnstr_name = restore_constructor_name(aux_env, cnstr_name);
        ext[2 + orig_ntypes + 3 * r] = new_cnstr_name;
        ext[2 + orig_ntypes + 3 * r + 1] = rules[1 + 3 * r + 1];
        ext[2 + orig_ntypes + 3 * r + 2] = new_rhs;
      }
      K.check_name(new_rec_name);
      Decl* d = new_decl();
      *d = *rec_info;
      d->name = new_rec_name;
      d->type = new_rec_type;
      d->ext = ext;
      new_env.add(d);
      new_rec_names.push(new_rec_name);
    };

    for (u32 i = 0; i < orig_ntypes; i++) {
      const Decl* ind_info = aux_env.find(orig_names[i]);
      K.check_name(ind_info->name);
      Decl* d = new_decl();
      *d = *ind_info;
      // only the `all` field changes
      const u32* old_ext = ind_info->ext;
      const u32* old_ctors = old_ext + 1 + old_ext[0];
      u32* ext = S.arena.make<u32>(orig_ntypes + old_ctors[0] + 2);
      ext[0] = orig_ntypes;
      for (u32 k = 0; k < orig_ntypes; k++) ext[1 + k] = orig_names[k];
      ext[1 + orig_ntypes] = old_ctors[0];
      for (u32 k = 0; k < old_ctors[0]; k++) ext[2 + orig_ntypes + k] = old_ctors[1 + k];
      d->ext = ext;
      new_env.add(d);
    }
    // The parameters `Ds` of each replaced occurrence `I Ds` appear nowhere in
    // the auxiliary declaration: check them here, in the final environment.
    K.new_tc();
    for (u32 i = 0; i < aux_expr.n; i++) K.check(aux_expr[i], D.lps, D.nlp);

    for (u32 i = 0; i < orig_ntypes; i++) {
      const Decl* ind_info = aux_env.find(orig_names[i]);
      const u32* ctors = ind_info->ext + 1 + ind_info->ext[0];
      for (u32 c = 0; c < ctors[0]; c++) {
        const Decl* cnstr_info = aux_env.find(ctors[1 + c]);
        E new_type = restore_nested(cnstr_info->type, aux_env, nullptr, nullptr);
        K.check_name(cnstr_info->name);
        Decl* d = new_decl();
        *d = *cnstr_info;
        d->type = new_type;
        new_env.add(d);
      }
      process_rec(mk_rec_name(orig_names[i]));
    }
    for (u32 i = 0; i < old_rec_names.n; i++) process_rec(old_rec_names[i]);

    // Check again everything that restoring rewrote.
    K.new_tc();
    for (u32 i = 0; i < orig_ntypes; i++) {
      const Decl* ind_info = new_env.find(orig_names[i]);
      const u32* ctors = ind_info->ext + 1 + ind_info->ext[0];
      for (u32 c = 0; c < ctors[0] && K.typed < 2; c++) K.check(K.get(ctors[1 + c])->type, D.lps, D.nlp);
    }
    RK::Lambdas first;   // the rules of all recursors begin with the same binders
    for (u32 i = 0; i < new_rec_names.n; i++) {
      const Decl* rec_info = K.get(new_rec_names[i]);
      if (!typed_recursor(new_rec_names[i])) K.check(rec_info->type, rec_info->lps, rec_info->nlp);
      const u32* rules = rec_info->ext + 1 + rec_info->ext[0];
      for (u32 r = 0; r < rules[0]; r++) K.check_next(rules[1 + 3 * r + 2], rec_info->lps, rec_info->nlp, first);
    }
  }
};

}  // namespace

void ref_add_inductive(RK& K, IndDecl& D) {
  Ind ind(K, D);
  ind.run();
}
