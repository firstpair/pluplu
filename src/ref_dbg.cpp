// Printing terms of a worker's store, for debugging.
#include "ref.h"

bool g_trace = false;

static void put_name(RStore& S, u32 id, FILE* f) {
  if (id == 0) { fputs("[anon]", f); return; }
  Vec<u32> parts;
  for (u32 c = id; c != 0; c = S.names.ent(c).pre) parts.push(c);
  for (u32 i = parts.n; i-- > 0;) {
    const NameEnt& en = S.names.ent(parts[i]);
    if (i + 1 != parts.n) fputc('.', f);
    if (name_kind(en) == NK_NUM) fprintf(f, "%llu", (unsigned long long)en.num);
    else fwrite(en.str, 1, name_len(en), f);
  }
}

static void put_level(RStore& S, Lv l, FILE* f) {
  const LEnt& e = S.lv.v[l];
  switch (e.kind) {
    case L_ZERO: fputc('0', f); break;
    case L_SUCC: {
      u64 k = S.lv.offset(l);
      Lv b = S.lv.base(l);
      if (S.lv.v[b].kind == L_ZERO) fprintf(f, "%llu", (unsigned long long)k);
      else { put_level(S, b, f); fprintf(f, "+%llu", (unsigned long long)k); }
      break;
    }
    case L_MAX: fputs("max(", f); put_level(S, e.a, f); fputc(',', f); put_level(S, e.b, f); fputc(')', f); break;
    case L_IMAX: fputs("imax(", f); put_level(S, e.a, f); fputc(',', f); put_level(S, e.b, f); fputc(')', f); break;
    default: put_name(S, e.a, f); break;
  }
}

static void put(RStore& S, E e, FILE* f, int depth) {
  if (depth > 40) { fputs("...", f); return; }
  const Node& x = S.n[e];
  switch (x.w & 15u) {
    case T_BVAR: fprintf(f, "#%u", x.a); break;
    case T_SORT: fputs("Sort ", f); put_level(S, x.a, f); break;
    case T_CONST: {
      put_name(S, x.a, f);
      const u32* ls = S.const_lvls(e);
      if (ls[0]) {
        fputs(".{", f);
        for (u32 i = 0; i < ls[0]; i++) { if (i) fputc(',', f); put_level(S, ls[1 + i], f); }
        fputc('}', f);
      }
      break;
    }
    case T_APP: {
      Vec<E> args;
      E h = S.get_app_args(e, args);
      fputc('(', f);
      put(S, h, f, depth + 1);
      for (u32 i = 0; i < args.n; i++) { fputc(' ', f); put(S, args[i], f, depth + 1); }
      fputc(')', f);
      break;
    }
    case T_LAM: case T_PI:
      fputs((x.w & 15u) == T_LAM ? "(fun " : "(Pi ", f);
      put_name(S, x.c & 0x3FFFFFFFu, f);
      fputs(" : ", f);
      put(S, x.a, f, depth + 1);
      fputs(", ", f);
      put(S, x.b, f, depth + 1);
      fputc(')', f);
      break;
    case T_LET:
      fputs("(let _ : ", f);
      put(S, x.a, f, depth + 1);
      fputs(" := ", f);
      put(S, x.b, f, depth + 1);
      fputs("; ", f);
      put(S, x.c, f, depth + 1);
      fputc(')', f);
      break;
    case T_PROJ:
      fputc('(', f);
      put(S, x.c, f, depth + 1);
      fputs(").", f);
      put_name(S, x.a, f);
      fprintf(f, ".%u", x.b);
      break;
    case T_NAT:
      if (S.nat_is_small(e)) fprintf(f, "%llu", (unsigned long long)S.nat_small(e));
      else fputs("<bignat>", f);
      break;
    case T_STR: fputs("<str>", f); break;
    case T_BYTES: fputs("<bytes>", f); break;
    case T_MDATA: fputs("(mdata ", f); put(S, x.a, f, depth + 1); fputc(')', f); break;
    case T_FVAR:
      fprintf(f, "@%u:", x.a);
      put_name(S, S.fvars[x.a].name_info & 0x3FFFFFFFu, f);
      break;
    default: fputs("?", f); break;
  }
}

void dbg_term(RStore& S, const char* label, E e) {
  fprintf(stderr, "%s [%u, lbr %u]: ", label, e, S.lbr(e));
  put(S, e, stderr, 0);
  fputc('\n', stderr);
}
