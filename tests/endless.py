#!/usr/bin/env python3
"""Comparisons of two calls F a and F b where one of the two ways is very long.

Run with python3 tests/endless.py ./pluplu [path/to/leanchecker].

Lean compares the arguments first, whatever that takes, and unfolds F if they
differ. The fast kernel cannot know which way is short, so it goes both of them
by turns. Here comparing a and b takes some hundred thousand steps, d and e some
ten thousand; and F is a recursion on a large number, or takes long to unfold,
or does not depend on its argument. What Lean accepts the fast kernel has to
accept by itself.

And decisions that come back to the same computation 2^64 times. There are two
ways to evaluate a closed decision too, and only one of them remembers results.

At last files with a wrong record, after which there is nothing but records that
no kernel is ever done with. Who goes through such a file in order rejects it at
once. So one of our threads has to get to what is wrong too, however the records
are shared out among them. (Lean takes the constants in the order of a table of
its own, and may never get there. It is asked about the rest of the file.)
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SOURCE = Path(".data/arena/good/perf/short-circuit-and.ndjson")
NEEDED = {"Nat.add", "Nat.mul", "Nat.casesOn", "Prod.casesOn", "Nat.decEq", "Decidable.decide"}
HUGE = 10**9
DEPTH = 13          # the numbers a, b and c are sums over 2^13 leaves,
LESS = 10           # and d, e and f over 2^10
MOST = 2            # million steps, while no case needs half of that
STUCK = 12          # records without end, more than there are threads


def export(lhs, rhs, wrong_at=None, stuck=STUCK):
    rows, names, count, needed = [], [""], 0, set(NEEDED)
    for line in SOURCE.open():
        r = json.loads(line)
        rows.append(r)
        if "in" in r:
            part = r.get("str", r.get("num"))
            names.append((names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip("."))
        count += "ie" in r
        if "def" in r:
            needed.discard(names[r["def"]["name"]])
            if not needed:
                break
    one = next(r["il"] for r in rows if r.get("succ") == 0)

    def expr(**fields):
        nonlocal count
        rows.append(dict(ie=count, **fields))
        count += 1
        return count - 1

    def var(i):
        return expr(bvar=i)

    def lit(n):
        return expr(natVal=str(n))

    def binder(kind, ty, body):
        return expr(**{kind: dict(name=0, binderInfo="default", type=ty, body=body)})

    def lam(ty, body):
        return binder("lam", ty, body)

    def pi(ty, body):
        return binder("forallE", ty, body)

    def apply(f, *args):
        for a in args:
            f = expr(app=dict(fn=f, arg=a))
        return f

    def call(name, *args, us=()):
        return apply(expr(const=dict(name=names.index(name), us=list(us))), *args)

    def declare(name, ty, value, hints=None):
        key = len(names)
        names.append(name)
        rows.append({"in": key, "str": dict(pre=0, str=name)})
        rows.append({"def": dict(name=key, type=ty, value=value, all=[key], levelParams=[], safety="safe",
                                 hints=hints or {"regular": 100 + len(names)})})

    nat = call("Nat")
    fn = pi(nat, nat)
    pair = call("Prod", nat, nat, us=[0, 0])

    def mk(x, y):
        return call("Prod.mk", nat, nat, x, y, us=[0, 0])

    def project(t, i):
        return expr(proj=dict(typeName=names.index("Prod"), idx=i, struct=t))

    # tree n x adds up leaf over the 2^n numbers from 2^n x on.
    def tree(name, leaf):
        twice = call("Nat.mul", lit(2), var(0))
        both = call("Nat.add", apply(var(1), twice), apply(var(1), call("Nat.succ", twice)))
        declare(name, pi(nat, fn), lam(nat, call(
            "Nat.rec", lam(nat, fn), lam(nat, leaf), lam(nat, lam(fn, lam(nat, both))), var(0), us=[one])))

    tree("tree1", call("Nat.succ", var(0)))
    tree("tree2", call("Nat.add", lit(1), var(0)))
    tree("tree3", call("Nat.add", lit(2), var(0)))
    number = {k: call(f"tree{i}", lit(DEPTH), lit(0)) for i, k in enumerate("abc", 1)}
    number |= {k: call(f"tree{i}", lit(LESS), lit(0)) for i, k in enumerate("def", 1)}

    # The same number again, but every round wants to see the one before.
    def spin(x):
        again = call("Nat.casesOn", lam(nat, nat), var(0), lit(0), lam(nat, call("Nat.succ", var(0))), us=[one])
        return call("Nat.rec", lam(nat, nat), x, lam(nat, lam(nat, again)), lit(HUGE), us=[one])

    # Takes time, and forgets the argument.
    def long():
        return call("tree1", lit(DEPTH), call("Nat.mul", lit(0), var(0)))

    declare("spin", fn, lam(nat, spin(var(0))))
    declare("spinAbbrev", fn, lam(nat, spin(var(0))), "abbrev")
    declare("later", fn, lam(nat, call("spinAbbrev", call("Nat.succ", var(0)))))
    declare("forget", fn, lam(nat, long()))
    declare("keep", fn, lam(nat, call("Nat.add", long(), var(0))))
    again = call("Prod.casesOn", nat, nat, lam(pair, pair), var(0), lam(nat, lam(nat, mk(var(1), var(0)))),
                 us=[one, 0, 0])
    declare("spinPair", pi(nat, pair), lam(nat, call(
        "Nat.rec", lam(nat, pair), mk(var(0), var(0)), lam(nat, lam(pair, again)), lit(HUGE), us=[one])))
    # The fields by functions, as a structure comes with them.
    declare("left", pi(pair, nat), lam(pair, project(var(0), 0)), "abbrev")
    declare("right", pi(pair, nat), lam(pair, project(var(0), 1)), "abbrev")
    # The first half forgets the argument, the second one is the argument.
    declare("half", pi(nat, pair), lam(nat, mk(long(), var(0))))

    # The argument, or such a pair, but only after a while.
    def late(ty, get):
        after = call("Nat.casesOn", lam(nat, ty), call("tree1", lit(DEPTH), lit(0)), get(0), lam(nat, get(1)), us=[one])
        return lam(nat, after)

    declare("late", fn, late(nat, var))
    declare("latePair", pi(nat, pair), late(pair, lambda i: mk(lit(5), var(i))))

    # Nothing but zeros to add up, 2^64 of them.
    deeper = apply(var(1), call("Nat.succ", var(0)))
    declare("zeros", nat, call(
        "Nat.rec", lam(nat, fn), lam(nat, lit(0)), lam(nat, lam(fn, lam(nat, call("Nat.add", deeper, apply(
            var(1), call("Nat.succ", var(0))))))), lit(64), lit(0), us=[one]))

    def side(text):
        head, *which = text.split()
        if not which:
            return call(head)
        if head == "zeros=":
            n = lit(int(which[0]))
            return call("Decidable.decide", call("Eq", nat, call("zeros"), n, us=[one]),
                        call("Nat.decEq", call("zeros"), n))
        t = call(head, number[which.pop(0)])
        if which and which[0] in ("left", "right"):
            return call(which[0], t)
        return project(t, int(which[0])) if which else t

    if wrong_at is not None:
        # Records that are right, of the same size, but for one of them.
        for i in range(STUCK):
            for k in range(200):
                lit(1000 * i + k)
            declare(f"right{i}", nat, call("Nat") if i == wrong_at else lit(i))
        # The sums of 2^60 numbers, in records that are larger.
        for i in range(stuck):
            for k in range(300):
                lit(10**6 + 1000 * i + k)
            ways = [call(f"tree{1 + j}", lit(60), lit(i)) for j in range(2)]
            declare(f"stuck{i}", call("Eq", nat, *ways, us=[one]), call("Eq.refl", nat, ways[1], us=[one]))
        return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)

    ty = call("Bool") if rhs.startswith("Bool.") else nat
    lhs, rhs = side(lhs), side(rhs)
    declare("probe", call("Eq", ty, lhs, rhs, us=[one]), call("Eq.refl", ty, rhs, us=[one]))
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


CASES = [
    # a and b are equal, c is another number; the same for d, e and f
    ("spin a", "spin b", True),
    ("later a", "later b", True),
    ("spinPair a 0", "spinPair b 0", True),
    ("spinPair a 1", "spinPair b 1", True),
    ("spinPair a left", "spinPair b left", True),
    ("spinPair a right", "spinPair b right", True),
    ("forget a", "forget b", True),
    ("forget a", "forget c", True),
    ("keep a", "keep b", True),
    ("keep a", "keep c", False),
    ("half a 0", "half c 0", True),
    ("half a 1", "half b 1", True),
    ("half a 1", "half c 1", False),
    ("half a left", "half c left", True),
    ("half a left", "half c 0", True),
    ("half a right", "half b right", True),
    ("half a right", "half c right", False),
    ("late d", "late e", True),
    ("late d", "late f", False),
    ("late a", "late c", False),
    ("latePair d 0", "latePair f 0", True),
    ("latePair d 1", "latePair e 1", True),
    ("latePair d 1", "latePair f 1", False),
    ("latePair d left", "latePair f left", True),
    ("latePair d right", "latePair e right", True),
    ("latePair d right", "latePair e 1", True),
    ("latePair d right", "latePair f right", False),
    ("zeros= 0", "Bool.true", True),
    ("zeros= 0", "Bool.false", False),
    ("zeros= 1", "Bool.false", True),
    ("zeros= 1", "Bool.true", False),
]


def main():
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    binary, oracles = sys.argv[1], sys.argv[2:3]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "endless.ndjson"
        for lhs, rhs, right in CASES:
            path.write_text(export(lhs, rhs))
            runs = [([o, "--silent", "--from-export", path], {}, "") for o in oracles]
            runs.append(([binary, "-v", "-j", "1", path], {"PLU_BOTH": "1"}, " 0 disagreements,"))
            if right:
                runs.append(([binary, "-v", "-j", "1", path], {}, " 0 given up"))
            for cmd, more, said in runs:
                p = subprocess.run(cmd, env=dict(env, **more), text=True, capture_output=True, timeout=60)
                if p.returncode != int(not right) or said not in p.stderr:
                    raise SystemExit(f"{lhs} = {rhs}: {cmd} {more} got {p.returncode}\n{p.stdout}\n{p.stderr}")
                if "given up" in said and float(re.search(r"([\d.]+)M steps", p.stderr)[1]) > MOST:
                    raise SystemExit(f"{lhs} = {rhs}: took too many steps\n{p.stderr}")
        files = 0
        for wrong_at in (0, 1, 4, 7, STUCK - 1):
            path.write_text(export("", "", wrong_at))
            rest = Path(tmp) / "rest.ndjson"
            rest.write_text(export("", "", wrong_at, 0))
            runs = [([o, "--silent", "--from-export", rest], {}) for o in oracles]
            for j in (1, 2, 3, 8):
                for parts in "01":
                    # 250: the endless ones are large, and are begun first by all threads but one
                    for more in ({}, {"PLU_LARGE": "1"}, {"PLU_LARGE": "250"}, {"PLU_LARGE": "250", "PLU_COLD": "1"}):
                        runs.append(([binary, "-j", str(j), path], {"PLU_PARTS": parts, **more}))
            for cmd, more in runs:
                try:
                    p = subprocess.run(cmd, env=dict(env, **more), text=True, capture_output=True, timeout=60)
                except subprocess.TimeoutExpired:
                    raise SystemExit(f"record {wrong_at} is wrong: {cmd} {more} does not get to it")
                if p.returncode != 1:
                    raise SystemExit(f"record {wrong_at} is wrong: {cmd} {more} got {p.returncode}\n{p.stdout}\n{p.stderr}")
            files += 1
    print(len(CASES), "comparisons and", files, "files with something wrong before what never ends: all right")


if __name__ == "__main__":
    main()
