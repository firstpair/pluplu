// GenMap and IdTable of src/base.h beside the standard ones. They are emptied in
// constant time, use less of their memory after each time that they held little, and
// grow within the memory that they have. An entry of an earlier time must never be
// found again, and none of the present one may be lost.
//
//   c++ -std=c++23 -O2 tests/tables_test.cpp src/base.cpp -o tables_test -lpthread && ./tables_test [ROUNDS]
#include <stdio.h>
#include <stdlib.h>
#include <random>
#include <unordered_map>
#include <utility>
#include <vector>
#include "../src/base.h"

static std::mt19937_64 rng(20261231);
static u64 below(u64 n) { return rng() % n; }
static void wrong(const char* what, u64 round) {
  printf("%s in round %llu\n", what, (unsigned long long)round);
  exit(1);
}
// Mostly a few entries, sometimes very many.
static u32 how_many() {
  const u64 x = below(100);
  return (u32)(x < 60 ? below(20) : x < 90 ? below(400) : x < 99 ? below(6000) : below(60000));
}

static u64 ups = 0, downs = 0, wraps = 0, looked = 0;
template <class T> static void count(const T& t, u32 mask, u32 room, u32 gen) {
  ups += t.mask > mask;
  downs += t.mask < mask;
  wraps += t.gen < gen && t.room == room;   // new memory has stamps of its own
}

static void maps(u32 rounds) {
  GenMap m;
  std::unordered_map<u64, u32> is;
  std::vector<u64> earlier;                 // keys of the times before
  for (u32 r = 0; r < rounds; r++) {
    if (r % 97 == 5) {                      // the next stamps are the last ones that there are
      m.clear();
      is.clear();
      if (m.t) {
        for (size_t i = 0; i <= m.room; i++) m.t[i].gen = 0xFFFFFFF0u - (u32)below(4);
        m.gen = 0xFFFFFFF1u + (u32)below(14);
      }
    }
    const u32 n = how_many();
    const u64 range = 1 + below(4 * (u64)n + 1);
    for (u32 i = 0; i < n; i++) {
      const u64 k = below(4) ? below(range) : below(range) << 32 | below(3);
      const u32 v = (u32)rng();
      const u32 mask = m.mask, room = m.room, gen = m.gen;
      bool found;
      u32* const s = m.slot(k, &found);
      if (found != (is.count(k) != 0)) wrong("a key is there or not, unlike in the standard map", r);
      if (found && *s != is[k]) wrong("another value", r);
      *s = v;
      is[k] = v;
      count(m, mask, room, gen);
      if (m.count != is.size()) wrong("another number of keys", r);
    }
    for (const auto& [k, v] : is) {
      const u32* const s = m.find(k);
      if (!s || *s != v) wrong("a key is lost", r);
      looked++;
    }
    for (u32 i = 0; i < 200; i++) {
      const u64 k = !earlier.empty() && i % 2 ? earlier[below(earlier.size())] : below(2 * range + 9);
      if (m.has(k) != (is.count(k) != 0)) wrong("a key of an earlier time", r);
      looked++;
    }
    if (earlier.size() > 5000) earlier.clear();
    for (const auto& [k, v] : is)
      if (earlier.size() < 9000) earlier.push_back(k);
    const u32 mask = m.mask, room = m.room, gen = m.gen;
    m.clear();
    count(m, mask, room, gen);
    is.clear();
  }
}

// Ids are numbers of strings of a list, and equal strings are to have one id.
static void sets(u32 rounds) {
  IdTable t;
  std::vector<u64> what;
  std::unordered_map<u64, u32> is;
  if (rounds % 2) t.init(64);
  else t.clear();
  for (u32 r = 0; r < rounds; r++) {
    if (r % 89 == 7) {
      t.clear();
      what.clear();
      is.clear();
      for (size_t i = 0; i <= t.room; i++) t.t[i].gen = 0xFFFFFFF0u - (u32)below(4);
      t.gen = 0xFFFFFFF1u + (u32)below(14);
    }
    const u32 n = how_many();
    const u64 range = 1 + below(4 * (u64)n + 1);
    const auto hash = [](u64 x) { return mix64(x * 5 / 4); };   // some have the same
    for (u32 i = 0; i < n; i++) {
      const u64 x = below(range);
      u32 where;
      const u32 id = t.find(hash(x), [&](u32 y) { return what[y] == x; }, &where);
      const auto it = is.find(x);
      if (id != (it == is.end() ? NONE : it->second)) wrong("an id is there or not, unlike in the standard map", r);
      looked++;
      if (id != NONE) continue;
      is[x] = (u32)what.size();
      what.push_back(x);
      const u32 mask = t.mask, room = t.room, gen = t.gen;
      t.add(where, (u32)what.size() - 1, [&](u32 y) { return hash(what[y]); });
      count(t, mask, room, gen);
    }
    if (t.count != what.size()) wrong("another number of ids", r);
    for (u32 i = 0; i < what.size(); i++) {
      u32 where;
      if (t.find(hash(what[i]), [&](u32 y) { return what[y] == what[i]; }, &where) != i) wrong("an id is lost", r);
      looked++;
    }
    const u32 mask = t.mask, room = t.room, gen = t.gen;
    t.clear();
    count(t, mask, room, gen);
    what.clear();
    is.clear();
  }
}

int main(int argc, char** argv) {
  const u32 rounds = argc > 1 ? (u32)atoi(argv[1]) : 20000;
  maps(rounds);
  sets(rounds);
  sets(rounds + 1);
  printf("%llu lookups; %llu times larger, %llu times smaller, %llu times the stamps began anew: all right\n",
         (unsigned long long)looked, (unsigned long long)ups, (unsigned long long)downs, (unsigned long long)wraps);
  if (!ups || !downs || !wraps) {
    printf("not all of it was tried\n");
    return 1;
  }
}
