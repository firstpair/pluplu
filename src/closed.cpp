// Call-by-need reduction for closed Boolean comparisons. Ordinary FK values
// live for a whole declaration. A large proof by computation can use millions
// of intermediates even when only a few of them are live. Keep those in a
// separate heap, and return only a constructor name to the comparison.
//
// This is a positive shortcut. It neither infers types nor marks a term as
// checked. Any operation outside this subset goes back to normal conversion.
#include "fast.h"
#include "ref.h"

namespace {

struct Unknown {};
[[noreturn]] NOINLINE void stop() { throw Unknown{}; }

using Id = u32;
enum Kind : u32 {
  ROW, FK_VALUE,               // thunks: export row + environment, or FK value
  LAMBDA, CTOR, NUM,           // body + environment, constructor + fields, small Nat
  BIG,                         // index in the current space's table of numerals
  BIND,                        // thunk + parent
  RANGE,                       // every numeral in [0,x), with x > 1
  UNAVAILABLE,                 // an erased proof, never forced successfully
  MOVED
};
struct Cell {
  Kind kind;
  u32 x;
  Id env;
};

// The ordinary kernel interns each literal for a whole declaration. A
// decision, on the other hand, may keep only a handful of its large
// intermediates alive. Copy these with the thunks that still need them.
struct Numbers {
  // A BIG denotes value >> shift. It must remain too large for NUM.
  // In particular, a constructor case can rely on it being positive.
  struct Entry { const BN* value; u32 moved, shift; };
  Arena digits;
  Vec<Entry> table;
  ~Numbers() { digits.free_all(); }

  u32 add(const BN* value, u32 shift = 0) {
    table.push({value, NONE, shift});
    return table.n - 1;
  }
};

struct Machine {
  FK& k;
  explicit Machine(FK& kernel) : k(kernel) {}
  Vec<Cell> space[2];
  Vec<Cell>* heap = &space[0];
  Numbers numbers[2];
  Numbers* nums = &numbers[0];
  Vec<Id> stack;               // update slot followed by arguments, last argument first
  // Reuse thunks for closed arguments, including literal lists and numerals.
  struct Slot { u32 row; Id id; };
  static constexpr u32 SLOTS = 128;
  Slot closed[SLOTS] = {};
  u32 list_row = NONE;
  Vec<Id> prefix;              // heads seen so far, then the remaining tail
  bool indexing = false;
  bool try_ranges = true, used_range = false;
  bool large_numbers = false;
  u32 depth = 0;
  u32 fuel = 1u << 30;
  // At most 12 MiB for the cells. Count digit storage separately, since
  // a single shift can create a number as large as thousands of cells.
  static constexpr u32 LIMIT = 1u << 19;
  static constexpr u32 DIGITS = 8u << 20;
  static constexpr u32 MAX_BYTES = 1u << 19;

  u64 last = 0, longer = 0;    // no step beyond these
  bool late = false;           // it stopped for that reason

  void tick() {
    if (UNLIKELY(k.steps >= last)) out_of_time();
    k.steps++;
  }
  NOINLINE void out_of_time() {
    // It is worth going on while we share a list prefix or collect large
    // numbers. Elsewhere the ordinary kernel, which has a cache, may do
    // with a fraction of the steps.
    if (last < longer && (prefix.n || large_numbers)) {
      last = longer;
      return;
    }
    // Leave through stop(), so these temporary spaces are freed even
    // when the enclosing FK reduction runs up against a step limit.
    late = true;
    stop();
  }

  Id alloc(Cell c) {
    Id i = heap->n;
    if (UNLIKELY(i >= LIMIT)) stop();
    heap->push(c);
    return i;
  }

  // Only at the top of the evaluation loop. Across a recursive force(),
  // live references are in stack, closed and prefix. The caller retains only
  // row numbers, names, small numbers and stack offsets. No FK pointer refers back.
  NOINLINE void collect(Cell& cur) {
    Vec<Cell>& to = heap == &space[0] ? space[1] : space[0];
    Numbers& dest = nums == &numbers[0] ? numbers[1] : numbers[0];
    dest.digits.reset();
    dest.table.clear();
    to.clear();
    to.reserve(LIMIT);  // each source cell is copied at most once
    to.push({});
    auto copy = [&](Id i) -> Id {
      if (!i) return 0;
      Cell& c = (*heap)[i];
      if (c.kind != MOVED) {
        to.push(c);
        c = {MOVED, to.n - 1, 0};
      }
      return c.x;
    };
    auto move = [&](Cell& c) {
      c.env = copy(c.env);
      if (c.kind == BIND) c.x = copy(c.x);
      if (c.kind == BIG) {
        auto& item = nums->table[c.x];
        if (item.moved == NONE) {
          // A pending shift is nonzero, so bn_shr copies into the new space.
          const BN* v = item.shift ? bn_shr(dest.digits, item.value, item.shift)
                                   : bn_from_limbs(dest.digits, item.value->d, item.value->n);
          item.moved = dest.add(v);
          if (dest.digits.total > DIGITS / 2) stop();
        }
        c.x = item.moved;
      }
    };
    move(cur);
    for (Id& i : stack) i = copy(i);
    for (Slot& s : closed) s.id = copy(s.id);
    for (Id& i : prefix) i = copy(i);
    for (u32 i = 1; i < to.n; i++) move(to[i]);
    heap = &to;
    nums = &dest;
    if (to.n > LIMIT / 2) stop();
  }

  Id extend(u32 body, Id val, Id env) {
    u32 mask = node_sup(G.nodes[body].w);
    if (!mask) return 0;
    return alloc({BIND, mask & 1 ? val : 0, mask > 1 ? env : 0});
  }

  Id lookup(Id env, u32 i) {
    if (i >= 4096) stop();
    while (env) {
      Cell c = (*heap)[env];
      if (c.kind != BIND) stop();
      if (!i) {
        if (!c.x) stop();
        return c.x;
      }
      i--;
      env = c.env;
    }
    stop();
  }

  // FK stores a closure's captures in order of the set bits, including
  // variables used only by its domain. Rebuild the slots of its own row.
  Id captures(V v) {
    u64 mask = k.reads(k.at(v).a);
    if (mask >> 63) stop();
    u32 n = __builtin_popcountll(mask);
    Id env = 0;
    for (u32 i = mask ? 64 - __builtin_clzll(mask) : 0; i; i--) {
      Id x = (mask >> (i - 1)) & 1 ? alloc({FK_VALUE, k.rest(v)[--n], 0}) : 0;
      env = alloc({BIND, x, env});
    }
    return env;
  }

  Id delay(u32 row, Id env) {
    const Row& t = G.nodes[row];
    if (node_tag(t.w) == T_BVAR) return lookup(env, t.a);
    if (node_sup(t.w)) return alloc({ROW, row, env});
    if (t.w & F_LPARAM) return alloc({ROW, row, 0});
    Slot& s = closed[row % SLOTS];
    if (!s.id || s.row != row) s = {row, alloc({ROW, row, 0})};
    return s.id;
  }

  // Constructor fields are in declaration order. Projection skips the
  // parameters. A recursor supplies its own parameters to the rule.
  Cell project(u32 name, u32 idx, Id object) {
    Cell c = force(object);
    if (c.kind != CTOR) stop();
    const Decl* ctor = k.find(c.x);
    if (!ctor || ctor->kind != DK_CTOR || ctor->n1 != name || idx >= ctor->n4) stop();
    return (*heap)[lookup(c.env, idx)];
  }

  // Erasing universes is harmless for beta, zeta, delta and projections.
  // For iota require a major premise in a syntactic successor sort, so
  // it can never be a proof at any instantiation. Skip K and eta entirely.
  Cell iota(const Decl* rec, u32 count) {
    u64 fixed = (u64)rec->n1 + rec->n3 + rec->n4;
    u64 pos = fixed + rec->n2;
    if (pos >= count || (rec->flags & RF_K)) stop();
    const Decl* ind = k.find(k.major_induct(rec));
    if (!ind || ind->kind != DK_INDUCT || (k.format >= 32 && !(ind->flags & IF_LARGE_ELIM))) stop();
    u32 type = ind->type;
    while (node_tag(G.nodes[type].w) == T_PI) type = G.nodes[type].b;
    const Row& sort = G.nodes[type];
    if (node_tag(sort.w) != T_SORT || G.levels[sort.a].kind != L_SUCC) stop();

    Cell major = force(stack[stack.n - 1 - pos]);
    if (major.kind == NUM || major.kind == BIG) {
      if (!P.nat_ok || ind->name != WK.Nat) stop();
      if (major.kind == NUM && !major.x) major = {CTOR, WK.Nat_zero, 0};
      else {
        Cell pred = major.kind == NUM ? Cell{NUM, major.x - 1, 0} : numeral(bn_pred(nums->digits, big(major)));
        major = {CTOR, WK.Nat_succ, alloc({BIND, alloc(pred), 0})};
      }
    }
    if (major.kind != CTOR) stop();
    const Decl* ctor = k.find(major.x);
    if (!ctor || ctor->kind != DK_CTOR || ctor->n1 != ind->name) stop();
    const u32* rules = rec->ext + 1 + rec->ext[0];
    const u32* rule = rules + 1;
    u32 left = rules[0];
    while (left && rule[0] != major.x) { rule += 3; left--; }
    if (!left || rule[1] != ctor->n4) stop();
    u32 body = rule[2];
    Id env = 0;
    auto bind = [&](Id arg) {
      const Row& n = G.nodes[body];
      if (node_tag(n.w) != T_LAM) stop();
      env = extend(n.b, arg, env);
      body = n.b;
    };
    // As in FK::ind_reduce: parameters, motives, minors, then fields.
    // Drop the indices and major premise. Leave any extra arguments pending.
    for (u32 i = 0; i < fixed; i++) bind(stack.pop());
    stack.n -= rec->n2 + 1;
    for (Id f = major.env; f; f = (*heap)[f].env) bind((*heap)[f].x);
    return {ROW, body, env};
  }

  u32 number(Id id) {
    Cell v = force(id);
    if (v.kind != NUM) stop();
    return v.x;
  }

  Cell numeral(const BN* v) {
    if (v->n <= 1 && bn_low(v) <= 0xFFFFFFFFu) return {NUM, (u32)bn_low(v), 0};
    if (bn_bytes(v) > MAX_BYTES || nums->table.n >= LIMIT) stop();
    if (bn_bytes(v) >= 4096) large_numbers = true;
    return {BIG, nums->add(v), 0};
  }

  Cell numeral(u64 n) {
    if (n <= 0xFFFFFFFFu) return {NUM, (u32)n, 0};
    return numeral(bn_from_u64(nums->digits, n));
  }

  const BN* big(Cell v) {
    if (v.kind == NUM) return bn_from_u64(nums->digits, v.x);
    if (v.kind != BIG) stop();
    auto& item = nums->table[v.x];
    if (item.shift) {
      item.value = bn_shr(nums->digits, item.value, item.shift);
      item.shift = 0;
    }
    return item.value;
  }

  Cell shifted(Cell lhs, Cell rhs) {
    if (rhs.kind == BIG) return {NUM, 0, 0};  // at least 2^32 bits
    if (!rhs.x) return lhs;
    DCHECK(lhs.kind == BIG);
    const auto item = nums->table[lhs.x];
    const u64 n = (u64)item.shift + rhs.x;
    if (bn_bits(item.value) <= n + 32) return numeral(bn_shr(nums->digits, item.value, n));
    // The result is still BIG. Delay the shift in case a mask will
    // discard most of it. The bit length of the input bounds n.
    if (nums->table.n >= LIMIT) stop();
    return {BIG, nums->add(item.value, (u32)n), 0};
  }

  Cell masked(Cell lhs, Cell rhs) {
    // The mask may name the same entry. Save the view before forcing it.
    const auto item = nums->table[lhs.x];
    const BN* mask = big(rhs);
    if (rhs.kind == BIG && mask->n <= 2 * (item.value->n - item.shift / 64)) {
      mask = bn_index(nums->digits, mask);
      nums->table[rhs.x].value = mask;
    }
    return numeral(bn_shr_and(nums->digits, item.value, item.shift, mask));
  }

  // Stay well below the kernel's literal size limits. A computation
  // outside this budget is retried by the ordinary reduction engine.
  Cell wide_op(NatOp op, Cell lhs, Cell rhs) {
    Arena& a = nums->digits;
    if (op == OP_SHR) return shifted(lhs, rhs);
    if (op == OP_LAND) {
      if (lhs.kind == BIG && nums->table[lhs.x].shift) return masked(lhs, rhs);
      if (rhs.kind == BIG && nums->table[rhs.x].shift) return masked(rhs, lhs);
    }
    const BN* x = big(lhs);
    const BN* y = big(rhs);
    switch (op) {
      case OP_ADD: return numeral(bn_add(a, x, y));
      case OP_SUB: return numeral(bn_sub(a, x, y));
      case OP_MUL: return numeral(bn_mul(a, x, y));
      case OP_MOD: return numeral(bn_mod(a, x, y));
      case OP_DIV: return numeral(bn_div(a, x, y));
      case OP_BEQ: return {CTOR, bn_eq(x, y) ? WK.Bool_true : WK.Bool_false, 0};
      case OP_BLE: return {CTOR, bn_cmp(x, y) <= 0 ? WK.Bool_true : WK.Bool_false, 0};
      case OP_LAND: return numeral(bn_and(a, x, y));
      case OP_LOR: return numeral(bn_or(a, x, y));
      case OP_XOR: return numeral(bn_xor(a, x, y));
      case OP_SHL:
        if (rhs.kind != NUM || bn_bytes(x) + rhs.x / 8 + 1 > MAX_BYTES) stop();
        return numeral(bn_shl(a, x, rhs.x));
      case OP_POW:
        if (rhs.kind != NUM || (rhs.x && bn_bytes(x) > MAX_BYTES / rhs.x)) stop();
        return numeral(bn_pow(a, x, rhs.x));
      default: stop();
    }
  }

  // The two operands vary independently over concrete numerals. Keep
  // a result only when every choice gives the same numeral or Boolean.
  // Even equal bounds do not tell us that two indices are the same.
  Cell uniform(NatOp op, Cell a, Cell b) {
    u32 lo_a = a.kind == NUM ? a.x : 0, hi_a = a.kind == NUM ? a.x : a.x - 1;
    u32 lo_b = b.kind == NUM ? b.x : 0, hi_b = b.kind == NUM ? b.x : b.x - 1;
    switch (op) {
      case OP_MUL: if (!hi_a || !hi_b) return {NUM, 0, 0}; break;
      case OP_SUB: if (hi_a <= lo_b) return {NUM, 0, 0}; break;
      case OP_DIV: if (!hi_b || hi_a < lo_b) return {NUM, 0, 0}; break;
      case OP_MOD: if (!hi_a || (lo_b == 1 && hi_b == 1)) return {NUM, 0, 0}; break;
      case OP_BEQ: if (hi_a < lo_b || hi_b < lo_a) return {CTOR, WK.Bool_false, 0}; break;
      case OP_BLE:
        if (hi_a <= lo_b) return {CTOR, WK.Bool_true, 0};
        if (lo_a > hi_b) return {CTOR, WK.Bool_false, 0};
        break;
      default: break;
    }
    stop();
  }

  // Only use native operations admitted by this export's prelude.
  // If an operation is not admitted the regular delta rule still applies.
  bool nat_op(u32 name, Cell& out) {
    NatOp op;
    if (name == WK.Nat_add) op = OP_ADD;
    else if (name == WK.Nat_sub) op = OP_SUB;
    else if (name == WK.Nat_mul) op = OP_MUL;
    else if (name == WK.Nat_mod) op = OP_MOD;
    else if (name == WK.Nat_div) op = OP_DIV;
    else if (name == WK.Nat_beq) op = OP_BEQ;
    else if (name == WK.Nat_ble) op = OP_BLE;
    else if (name == WK.Nat_pow) op = OP_POW;
    else if (name == WK.Nat_land) op = OP_LAND;
    else if (name == WK.Nat_lor) op = OP_LOR;
    else if (name == WK.Nat_xor) op = OP_XOR;
    else if (name == WK.Nat_shiftLeft) op = OP_SHL;
    else if (name == WK.Nat_shiftRight) op = OP_SHR;
    else return false;
    if (!P.op(op)) return false;
    // The right operand can trigger collection. Keep the forced left
    // operand rooted until then, and read back its relocated number.
    Cell lhs = force(stack.back());
    if (lhs.kind != NUM && lhs.kind != RANGE && lhs.kind != BIG) stop();
    Cell rhs = force(stack[stack.n - 2]);
    if (rhs.kind != NUM && rhs.kind != RANGE && rhs.kind != BIG) stop();
    lhs = (*heap)[stack.back()];
    stack.n -= 2;
    if (lhs.kind == RANGE || rhs.kind == RANGE) {
      if (lhs.kind == BIG || rhs.kind == BIG) stop();
      out = uniform(op, lhs, rhs);
      return true;
    }
    if (lhs.kind == BIG || rhs.kind == BIG) {
      out = wide_op(op, lhs, rhs);
      return true;
    }
    u32 a = lhs.x, b = rhs.x;
    u32 x;
    switch (op) {
      case OP_ADD: out = numeral((u64)a + b); return true;
      case OP_SUB: x = a > b ? a - b : 0; break;
      case OP_MUL: out = numeral((u64)a * b); return true;
      case OP_MOD: x = b ? a % b : a; break;
      case OP_DIV: x = b ? a / b : 0; break;
      case OP_BEQ: case OP_BLE:
        out = {CTOR, (op == OP_BEQ ? a == b : a <= b) ? WK.Bool_true : WK.Bool_false, 0};
        return true;
      case OP_LAND: x = a & b; break;
      case OP_LOR: x = a | b; break;
      case OP_XOR: x = a ^ b; break;
      case OP_SHR: x = b < 32 ? a >> b : 0; break;
      default: out = wide_op(op, lhs, rhs); return true;
    }
    out = {NUM, x, 0};
    return true;
  }

  // get (a :: as) 0 = a, get (a :: as) (i+1) = get as i.
  // The reference kernel has checked these equations with variables.
  // Index just the demanded prefix of one closed list. A nested lookup
  // during a force uses the ordinary rules, leaving this prefix alone.
  bool list_get(Cell& out) {
    const Cell xs = (*heap)[stack[stack.n - 3]];
    if (xs.kind != ROW || xs.env || !k.closed_row(xs.x) || (G.nodes[xs.x].w & F_LPARAM)) return false;
    const u32 row = xs.x;
    // The index itself can require other lookups. Evaluate it first,
    // then read the (possibly relocated) list argument from the stack.
    u32 i = number(stack[stack.n - 4]);
    if (i >= LIMIT / 8) stop();
    if (list_row != row) {
      list_row = row;
      prefix.clear();
      prefix.push(stack[stack.n - 3]);
    }
    indexing = true;
    while (prefix.n <= i + 1) {
      tick();
      Cell list = force(prefix.back());
      if (list.kind != CTOR || list.x != WK.List_cons) stop();
      prefix.back() = lookup(list.env, 0);
      prefix.push(lookup(list.env, 1));
    }
    indexing = false;
    stack.n -= 4;
    out = (*heap)[prefix[i]];
    return true;
  }

  // Nat.decidableBallLT n P H tests H 0, ..., H (n-1), in order.
  // The release fingerprint covers the recursion and Decidable's layout.
  // We need only the Boolean field. Missing proofs are thunks, so
  // any attempt to inspect one stops evaluation in force().
  bool bounded(Cell& out) {
    const u32 n = number(stack.back());
    u32 result = WK.Bool_true;
    const bool range = try_ranges && n > 1;
    for (u32 i = 0; i < n; i++) {
      tick();
      // force can move the heap. Reload H from the rooted argument stack.
      Cell h = force(stack[stack.n - 3]);
      if (h.kind != LAMBDA || node_tag(G.nodes[h.x].w) != T_LAM) return false;
      used_range |= range;
      Id index = alloc(range ? Cell{RANGE, n, 0} : Cell{NUM, i, 0});
      Id env = extend(h.x, index, h.env);
      u32 body = G.nodes[h.x].b;
      env = extend(body, alloc({UNAVAILABLE, 0, 0}), env);
      Cell d = force(alloc({ROW, body, env}));
      if (d.kind != CTOR || d.x != P.dec_intro) stop();
      Cell b = force(lookup(d.env, 0));
      if (b.kind != CTOR || b.env || (b.x != WK.Bool_true && b.x != WK.Bool_false)) stop();
      if (b.x == WK.Bool_false) {
        result = b.x;
        break;
      }
      if (range) break;
    }
    stack.n -= 3;
    Id proof = alloc({BIND, alloc({UNAVAILABLE, 0, 0}), 0});
    out = {CTOR, P.dec_intro, alloc({BIND, alloc({CTOR, result, 0}), proof})};
    return true;
  }

  Cell constant(u32 name, u32 levels, u32 count) {
    const Decl* d = k.find(name);
    if (!d || d->nlp != levels) stop();
    if (P.nat_ok && levels == 0) {
      if (count == 0 && name == WK.Nat_zero) return {NUM, 0, 0};
      if (count == 1 && name == WK.Nat_succ) {
        Cell v = force(stack.pop());
        if (v.kind == NUM) return numeral((u64)v.x + 1);
        return numeral(bn_succ(nums->digits, big(v)));
      }
      Cell v;
      if (count == 2 && nat_op(name, v)) return v;
    }
    if (name == P.ball_lt && count == 3) {
      Cell v;
      if (bounded(v)) return v;
    }
    if (name == P.list_get && count >= 4 && !indexing) {
      Cell v;
      if (list_get(v)) return v;
    }
    if (d->kind == DK_DEF) return {ROW, d->value, 0};
    if (d->kind == DK_REC) return iota(d, count);
    if (d->kind != DK_CTOR || (u64)d->n3 + d->n4 != count) stop();
    stack.n -= d->n3;
    Id fields = 0;
    for (u32 i = 0; i < d->n4; i++) fields = alloc({BIND, stack[stack.n - d->n4 + i], fields});
    stack.n -= d->n4;
    return {CTOR, name, fields};
  }

  Cell force(Id id) {
    Cell cur = (*heap)[id];
    if (cur.kind == CTOR || cur.kind == NUM || cur.kind == BIG || cur.kind == RANGE || cur.kind == LAMBDA) return cur;
    if (UNLIKELY(stack_below(g_stack_limit))) stop();   // not a decline: the machine has memory to free
    if (++depth > 8192) stop();
    stack.push(id);
    const u32 base = stack.n;
    for (;;) {
      if (UNLIKELY(!fuel-- || stack.n > LIMIT)) stop();
      tick();
      if (UNLIKELY(heap->n > LIMIT * 3 / 4 || nums->digits.total > DIGITS)) collect(cur);
      switch (cur.kind) {
        case FK_VALUE: {
          V v = cur.x;
          const Val& n = k.at(v);
          switch (k.tag(v)) {
            case V_APP:
              if (k.nargs(v) > 4096) stop();
              for (u32 i = 0; i < k.nargs(v); i++) stack.push(alloc({FK_VALUE, k.rest(v)[i], 0}));
              cur = {FK_VALUE, n.a, 0};
              break;
            case V_CONST: cur = constant(n.a, k.LP[n.b], stack.n - base); break;
            case V_LAM: cur = {LAMBDA, k.body_row(v), captures(v)}; break;
            case V_NAT:
              if (!P.nat_ok) stop();
              cur = k.nat_small(v) ? numeral(k.nat_u64(v)) : numeral(k.bigs[n.a]);
              break;
            case V_PROJ: cur = project(n.a, k.field(v), alloc({FK_VALUE, n.b, 0})); break;
            default: stop();
          }
          break;
        }
        case ROW: {
          const Row& n = G.nodes[cur.x];
          switch (node_tag(n.w)) {
            case T_APP: stack.push(delay(n.b, cur.env)); cur.x = n.a; break;
            case T_CONST: cur = constant(n.a, const_levels(n)[0], stack.n - base); break;
            case T_BVAR: cur = force(lookup(cur.env, n.a)); break;
            case T_LAM:
              if (stack.n > base) cur = {ROW, n.b, extend(n.b, stack.pop(), cur.env)};
              else cur = {LAMBDA, n.b, cur.env};
              break;
            case T_LET: cur = {ROW, n.c, extend(n.c, delay(n.b, cur.env), cur.env)}; break;
            case T_PROJ: cur = project(n.a, n.b, delay(n.c, cur.env)); break;
            case T_MDATA: cur.x = n.a; break;
            case T_NAT:
              if (!P.nat_ok) stop();
              cur = (n.w & F_X) ? numeral((const BN*)node_ptr(n)) : numeral(node_u64(n));
              break;
            default: stop();
          }
          break;
        }
        case LAMBDA:
          if (stack.n == base) goto done;
          cur.env = extend(cur.x, stack.pop(), cur.env);
          cur.kind = ROW;
          break;
        case NUM: case BIG: case RANGE: case CTOR:
          if (stack.n != base) stop();
          goto done;
        default: stop();
      }
    }
  done:
    // Memoizing a whole constructor can retain every prior iteration via
    // its delayed proof fields. Keep the original thunk in that case.
    Id slot = stack.pop();
    if (cur.kind != CTOR || !cur.env) (*heap)[slot] = cur;
    depth--;
    return cur;
  }
};
} // namespace

// 1 if v is `expected`, 0 if this evaluator cannot say so, and -1 if it might
// with more steps than these. See FK::decide.
int FK::closed_bool(V v, u32 expected, u64 budget) noexcept {
  if (tag(v) != V_APP || is_open(v) || probing || step_hard != step_limit || at(v).whnf) return 0;
  // A decision procedure can enumerate a large finite domain. For other
  // Bool computations the ordinary kernel typically shares more work.
  // This name only chooses the strategy. We still reduce its actual body.
  if (!is_const(at(v).a, WK.Decidable_decide)) return 0;
  // A name alone cannot identify a constructor application if it has
  // parameters, fields or universe arguments. Exports supply their own Bool.
  const Decl* d = find(expected);
  if (!d || d->kind != DK_CTOR || d->n1 != WK.Bool || d->nlp || d->n3 || d->n4) return 0;
  // When a symbolic index is observed, discard the entire speculative
  // heap. Every memoized thunk on the second pass uses concrete indices.
  for (u32 pass = 0; pass < 2; pass++) {
    Machine machine(*this);
    machine.try_ranges = pass == 0;
    const u64 left = steps < step_hard ? step_hard - steps : 0;
    machine.last = steps + (budget < left ? budget : left);
    machine.longer = steps + (budget * 512 < left ? budget * 512 : left);
    try {
      machine.alloc({});  // 0 is the empty environment
      Cell c = machine.force(machine.alloc({FK_VALUE, v, 0}));
      return c.kind == CTOR && c.x == expected && !c.env ? 1 : 0;
    } catch (Unknown&) {
      if (machine.late) return -1;
      if (!machine.used_range) break;
    }
  }
  return 0;
}
