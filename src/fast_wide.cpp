// The fast kernel once more, for processors with AVX-512. It puts together and
// compares a key of sixteen words at once, and has masks in registers of their
// own (vec.h). All else is the same, and so are the results.
//
// Which one runs is decided when the program starts. Everything that is
// compiled here for AVX-512 lies in a namespace of its own: if a function that
// others use too had a copy here, the linker might take that one for all, and
// the program would end on other processors. So headers that both copies share
// are included before that.
#include "kernel.h"
#include "level.h"
#include "prelude.h"
#include "probe.h"
#include "ref.h"
#include "wk.h"

#if defined(__x86_64__) && defined(__AVX2__) && defined(__SSE4_2__)
#include <immintrin.h>
#define PLU_WIDE 1
#if defined(__clang__)
#pragma clang attribute push(__attribute__((target("avx512f,avx512vl,avx512bw,avx512dq"))), apply_to = function)
#else
#pragma GCC push_options
#pragma GCC target("avx512f,avx512vl,avx512bw,avx512dq")
#endif
namespace wide {
#include "vec.h"
#include "fast.h"
#include "fast_eval.cpp"
#include "fast_whnf.cpp"
#include "fast_tc.cpp"
#include "closed.cpp"
}  // namespace wide
#if defined(__clang__)
#pragma clang attribute pop
#else
#pragma GCC pop_options
#endif

enum Which : u32 { NOBODY, EVERY_SECOND, ALL };

// Does the processor have it, and does the system keep these registers? The
// first processors that had it run slower while such registers are in use; the
// later ones have VBMI2 as well. There every second thread takes the wide one, so
// that main's report can compare the two at the same work on the same machine.
// For tests PLU_WIDE says which threads do: 0 none, 1 all, 2 every second.
static Which which() {
  const char* const v = getenv("PLU_WIDE");
  if (v && *v == '0') return NOBODY;
  __builtin_cpu_init();
  if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512vl") || !__builtin_cpu_supports("avx512bw") ||
      !__builtin_cpu_supports("avx512dq"))
    return NOBODY;
  u32 lo, hi;
  __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
  if ((lo & 0xE6) != 0xE6) return NOBODY;
  if (v) return *v == '2' ? EVERY_SECOND : ALL;
  return __builtin_cpu_supports("avx512vbmi2") ? EVERY_SECOND : NOBODY;
}
FastKernel* make_wide_kernel(u32 thread) {
  static const Which w = which();
  if (w == NOBODY || (w == EVERY_SECOND && !(thread & 1))) return nullptr;
  FastKernel* const k = new wide::FK();
  k->wide = true;
  return k;
}
#else
FastKernel* make_wide_kernel(u32) { return nullptr; }
#endif
