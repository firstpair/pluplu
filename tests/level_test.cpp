// Answers the questions of tests/level_oracle.lean with this checker's levels.
#include "../src/level.h"
#include <string>
#include <vector>
#include <fstream>
#include <iostream>
#include <sstream>

Store G;
u32 find_name_str(u32, const u8*, size_t) { return NONE; }
u32 find_name_num(u32, u64) { return NONE; }

static Names N;
static Levels L;

static Lv parse(const std::vector<std::string>& t, size_t& i) {
  const std::string& s = t[i++];
  if (s == "z") return L.zero;
  if (s == "s") return L.succ(parse(t, i));
  if (s == "m") { Lv a = parse(t, i); Lv b = parse(t, i); return L.mk(L_MAX, a, b); }
  if (s == "i") { Lv a = parse(t, i); Lv b = parse(t, i); return L.mk(L_IMAX, a, b); }
  // a parameter; dotted names have several components
  u32 n = 0;
  std::string rest = s.substr(1);
  size_t pos = 0;
  for (;;) {
    size_t dot = rest.find('.', pos);
    std::string comp = rest.substr(pos, dot == std::string::npos ? std::string::npos : dot - pos);
    bool digits = !comp.empty();
    for (char ch : comp) if (ch < '0' || ch > '9') digits = false;
    if (digits) n = N.num(n, std::stoull(comp));
    else n = N.str(n, (const u8*)comp.data(), comp.size());
    if (dot == std::string::npos) break;
    pos = dot + 1;
  }
  return L.param(n);
}
static std::string show(Lv l) {
  const LEnt& e = L.v[l];
  switch (e.kind) {
    case L_ZERO: return "z";
    case L_SUCC: return "s " + show(e.a);
    case L_MAX: return "m " + show(e.a) + " " + show(e.b);
    case L_IMAX: return "i " + show(e.a) + " " + show(e.b);
    default: {
      std::vector<u32> parts;
      for (u32 c = e.a; c; c = N.ent(c).pre) parts.push_back(c);
      std::string r = "p";
      for (size_t i = parts.size(); i-- > 0;) {
        const NameEnt& ne = N.ent(parts[i]);
        if (name_kind(ne) == NK_NUM) r += std::to_string(ne.num);
        else r += std::string((const char*)ne.str, name_len(ne));
        if (i) r += ".";
      }
      return r;
    }
  }
}
static std::vector<std::string> split(const std::string& s) {
  std::vector<std::string> r;
  std::istringstream is(s);
  std::string t;
  while (is >> t) r.push_back(t);
  return r;
}

int main(int argc, char** argv) {
  G.nnames = 1;
  G.nlevels = 1;
  static Arena arena;
  N.arena = &arena;
  L.init(&N);
  std::ifstream in(argv[1]);
  std::string line;
  while (std::getline(in, line)) {
    size_t bar = line.find(" | ");
    if (bar == std::string::npos) continue;
    std::vector<std::string> ta = split(line.substr(0, bar)), tb = split(line.substr(bar + 3));
    size_t i = 0;
    Lv u = parse(ta, i);
    i = 0;
    Lv v = parse(tb, i);
    bool e = L.is_equiv(u, v);
    bool g = L.geq(u, v);
    std::cout << (e ? "1" : "0") << " " << (g ? "1" : "0") << " " << show(L.normalize(u)) << " | "
              << show(L.normalize(v)) << "\n";
  }
  return 0;
}
