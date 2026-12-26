// How much work a guess may cost.
//
// Two calls of the same definition are equal if their arguments are, and
// trying that first can save a great deal of unfolding. It can also cost
// without bound: the arguments may be huge computations that the definition
// goes on to ignore. So the comparison of the arguments is tried on a budget,
// and when that is used up the definitions are unfolded instead.
//
// The budget follows the work done otherwise: steps outside of guesses earn
// steps for them. A guess that runs out doubles what the next may use, one
// that ends halves it again; and when more has been lost than earned only a
// short look is allowed.
#pragma once
#include "base.h"

struct ProbeBudget {
  static const u64 MOST = (u64)1 << 24, ADVANCE = 8192;
  u64 START = 8192, SHORT = 128, EARN16 = 32;   // EARN16: sixteenths of a step earned per step
  u64 limit = START;
  u64 lost = 0;       // steps of guesses that ran out
  u64 inside = 0;     // steps of all guesses
  u64 steps0 = 0;     // the step counter when the declaration began

  void begin(u64 steps) {
    limit = START;
    lost = 0;
    inside = 0;
    steps0 = steps;
  }
  u64 next(u64 steps) const {
    u64 earned = ADVANCE + EARN16 * (steps - steps0 - inside) / 16;
    return earned >= lost + limit ? limit : SHORT;
  }
  void ended(u64 spent) {
    inside += spent;
    if (limit > START) limit /= 2;
  }
  void ran_out(u64 spent) {
    inside += spent;
    lost += spent;
    if (limit < MOST) limit *= 2;
  }
};
