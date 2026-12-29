// Applications must be interned by the same key before and after a resize.
// Build with src/base.cpp, src/bignum.cpp, src/level.cpp and src/ref_term.cpp.
#include "../src/ref.h"
#include <cassert>
#include <cstdio>

Store G;
u32 find_name_str(u32, const u8*, size_t) { return NONE; }
u32 find_name_num(u32, u64) { return NONE; }
u32 export_let_name(u32) { return 0; }
void out_of_fuel() { throw OutOfFuel{}; }
#ifdef PLU_DEBUG
bool is_row(size_t) { return true; }
#endif

int main() {
  RStore s;
  s.init();
  // Not more terms than allowed, and as many as ever when the limit is gone.
  s.most = s.n.n + 100;
  u32 made = 0;
  try {
    for (;; made++) s.mk_bvar(made);
  } catch (OutOfFuel&) {
  }
  assert(made == 100 && s.n.n == s.most);
  s.most = RStore::ALL;
  for (u32 i = 0; i < 1000; i++) assert(s.mk_bvar(i) == s.mk_bvar(i));
  assert(s.n.n == s.mk_bvar(999) + 1);
  for (u32 round = 0; round < 5; round++) {
    const bool apart = round & 1;
    s.reset(apart);
    E a = s.mk_sort(s.lv.zero);
    // Start at id zero. Give each new child a first application, a
    // different pair with the same newer child, and a pair of equals.
    // Look up all three again after both arrays and the table have grown.
    Vec<E> chain;
    chain.push(a);
    for (u32 i = 0; i < 4096; i++) {
      E x = chain.back();
      E p = s.mk_app(a, x);
      E q = s.mk_app(x, a);
      E r = s.mk_app(x, x);
      assert((p == q) == (i == 0));
      chain.push(p);
      chain.push(q);
      chain.push(r);
    }
    for (u32 i = 0; i < 4096; i++) {
      E x = chain[3 * i];
      assert(s.mk_app(a, x) == chain[3 * i + 1]);
      assert(s.mk_app(x, a) == chain[3 * i + 2]);
      assert(s.mk_app(x, x) == chain[3 * i + 3]);
    }
    constexpr u32 size = 386;
    Vec<E> xs, apps;
    for (u32 i = 0; i < size; i++) xs.push(s.mk_bvar(i));

    // Insert enough distinct pairs to grow the table several times.
    for (u32 i = 0; i < size; i++) {
      for (u32 j = 0; j < size; j++) {
        E v = s.mk_app(xs[i], xs[j]);
        assert(s.is_app(v) && s.app_fn(v) == xs[i] && s.app_arg(v) == xs[j]);
        assert(s.lbr(v) == 1 + (i > j ? i : j));
        apps.push(v);
      }
    }
    const u32 count = s.n.n;
    for (u32 i = size; i-- > 0;)
      for (u32 j = size; j-- > 0;)
        assert(s.mk_app(xs[i], xs[j]) == apps.pop());
    assert(count == s.n.n);

    // The same open application under zero and one binder must be
    // instantiated at different offsets. The replacement also has a
    // loose variable, which must move past the binder.
    E pair = s.mk_app(xs[1], xs[0]);
    E both = s.mk_app(pair, s.mk_lam(0, a, pair));
    E repl[2] = {xs[3], a};
    E shifted = s.mk_lam(0, a, s.mk_app(xs[4], xs[0]));
    assert(s.instantiate(both, repl, 2) == s.mk_app(s.mk_app(a, xs[3]), shifted));
    E closed = s.mk_lam(0, a, s.mk_app(a, xs[0]));
    assert(s.instantiate_rev(both, repl, 2) == s.mk_app(s.mk_app(xs[3], a), closed));
    assert(s.instantiate1(xs[4], a) == xs[3]);
    assert(s.instantiate1(s.mk_lam(0, a, xs[0]), xs[3]) == s.mk_lam(0, a, xs[0]));

    // A replacement can itself be open. Substitute once, in the right
    // order, including when the head of the application is a variable.
    E args[3] = {xs[1], xs[7], a};
    E spine = s.mk_app(s.mk_app(a, xs[2]), xs[0]);
    assert(s.instantiate(spine, args, 3) == s.mk_app(s.mk_app(a, a), xs[1]));
    assert(s.instantiate_rev(spine, args, 3) == s.mk_app(s.mk_app(a, xs[1]), a));
    assert(s.instantiate(s.mk_app(xs[1], a), args, 3) == s.mk_app(xs[7], a));
    assert(s.instantiate_rev(pair, args, 3) == s.mk_app(xs[7], a));
    // A partial substitution lowers the remaining outer indices. A
    // nonzero start leaves the variables below it untouched.
    assert(s.instantiate(spine, args, 2) == s.mk_app(s.mk_app(a, xs[0]), xs[1]));
    assert(s.instantiate_core(spine, 1, args, 2, false) == s.mk_app(s.mk_app(a, xs[7]), xs[0]));

    // Nested inductives keep names apart but still compare modulo names.
    for (u32 i = 1; i < size; i++) {
      E x = s.mk_pi(i, a, xs[i]), y = s.mk_pi(i + 1, a, xs[i]);
      E p = s.mk_app(x, a), q = s.mk_app(y, a);
      assert((p != q) == apart && s.eq(p, q));
      E l = s.mk_let(apart ? i : 0, a, x, p, false);
      E m = s.mk_let(apart ? i + 1 : 0, a, y, q, false);
      p = s.mk_app(p, l);
      q = s.mk_app(q, m);
      assert((p != q) == apart && s.eq(p, q));
      assert(!s.eq(s.mk_app(q, p), s.mk_app(p, x)));
      assert(s.mk_app(p, a) != s.mk_app(a, p));
    }
  }
  puts("application keys and classes agree");
}
