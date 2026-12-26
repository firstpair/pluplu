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

// The search itself, over every safe declaration of the file.
bool has_cycle();

// Everything the declarations of this record mention, by representative.
void record_deps(u32 task, Vec<u32>& reps);
