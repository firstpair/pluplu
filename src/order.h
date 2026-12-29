// Could Lean have replayed this file?
//
// Lean adds a constant to the environment after the constants its type and
// value mention, and an inductive block, with all its types and constructors,
// in one step. A file whose declarations need each other in a circle has no
// such order, and Lean rejects it. Here every worker sees the whole file, so
// the circle has to be looked for: this is a question about the file, asked
// once, whichever kernel checks the declarations.
#pragma once
#include "store.h"
#include <atomic>
#include <thread>
#include <vector>

// f(from, to) for each piece of 0 .. n - 1 with `step` numbers, by so many threads.
template <class F> void in_parallel(int threads, u64 n, u64 step, F&& f) {
  std::atomic<u64> next{0};
  auto work = [&]() {
    for (;;) {
      u64 lo = next.fetch_add(step);
      if (lo >= n) break;
      f(lo, lo + step < n ? lo + step : n);
    }
  };
  std::vector<std::thread> ths;
  if (n > step)
    for (int i = 1; i < threads; i++) ths.emplace_back(work);
  work();
  for (auto& th : ths) th.join();
}

// The file's safe declaration of this name, or null.
const Decl* stored_decl(u32 name);

// The declaration that stands for d in the graph of dependencies: a block of
// inductive types, with its constructors and recursors, is one node, named by
// the first type it lists.
u32 rep_of(const Decl* d);

// Reads the order of the records off the file. Sets Task::careful on the
// records the fast kernel may not check, and returns true if the order of the
// file shows by itself that nothing is circular:
//
//  - every constant, definition, theorem and quotient names only records
//    before its own;
//  - every inductive record names only records before its own and itself;
//  - no block is spread over several records, so that "the record of a node"
//    means one place.
//
// Then every edge between two nodes leads to an earlier record. (Nodes within
// one record, and a block that names its own recursors, are the exception:
// the reference kernel, which alone checks blocks, reports those lookups; see
// RK::saw_forward_ref.) A file that is not so ordered may still be fine: it
// needs has_cycle().
bool file_order_is_replayable(int threads);

// The search itself, over every safe declaration of the file. Declines a file of
// format 3.1 in which the types of a block disagree about what is in it.
bool has_cycle();

// Lean 4.37 leaves the constants `Quot.mk`, `Quot.lift` and `Quot.ind` out of
// what it replays, for its kernel makes them together with `Quot`. Then it looks
// whether all four that the file states came out as it states them. So
// the three may only be stated as quotient constants, and beside `Quot` as one;
// and `Quot` may not be unsafe or partial, for then it is not replayed. True if
// this is so, or if the file is of format 3.2. (Whether the constants
// themselves are right is for RK::check_quot, and for RK::check_block should
// `Quot` be an inductive type.)
bool quot_comes_out();

// Everything the declarations of this record mention, by representative.
void record_deps(u32 task, Vec<u32>& reps);
