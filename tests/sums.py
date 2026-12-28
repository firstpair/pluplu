#!/usr/bin/env python3
"""Sums within sums of a variable and numbers: ((x + a) + b) + c against x + n.

Run with python3 tests/sums.py ./pluplu [path/to/leanchecker].

Lean takes one off both sides until they are the same, which is quick if only
the innermost number is large. The fast kernel adds the numbers up. What is
right it has to accept by itself and at once, however large the numbers are; and
what is wrong by one has to be rejected.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


SOURCE = Path(".data/arena/good/other/nat-lit-offset.ndjson")
STEPS = 2000


def export(case, offsets, total, plain, swap):
    rows, names, count = [], [""], 0
    for line in SOURCE.open():
        r = json.loads(line)
        if "thm" in r:
            break
        rows.append(r)
        if "in" in r:
            part = r.get("str", r.get("num"))
            names.append((names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip("."))
        count += "ie" in r
    one = next(r["il"] for r in rows if r.get("succ") == 0)

    def expr(**fields):
        nonlocal count
        rows.append(dict(ie=count, **fields))
        count += 1
        return count - 1

    def call(name, *args, us=()):
        f = expr(const=dict(name=names.index(name), us=list(us)))
        for a in args:
            f = expr(app=dict(fn=f, arg=a))
        return f

    def binder(kind, ty, body):
        return expr(**{kind: dict(name=0, binderInfo="default", type=ty, body=body)})

    nat = call("Nat")

    def add(x, n):
        n = expr(natVal=str(n))
        if plain:
            return call("Nat.add", x, n)
        return call("HAdd.hAdd", nat, nat, nat, call("instHAdd", nat, call("instAddNat"), us=[0]), x,
                    call("OfNat.ofNat", nat, n, call("instOfNatNat", n), us=[0]), us=[0, 0, 0])

    x, y = expr(bvar=0), expr(bvar=1)
    base = {"variable": x, "sum": call("Nat.add", x, y), "successor": call("Nat.succ", x)}[case]
    nested, flat = base, add(base, total)
    for n in offsets:
        nested = add(nested, n)
    sides = (flat, nested) if swap else (nested, flat)
    key = len(names)
    rows.append({"in": key, "str": dict(pre=0, str="sums")})
    ty = binder("forallE", nat, binder("forallE", nat, call("Eq", nat, *sides, us=[one])))
    proof = binder("lam", nat, binder("lam", nat, call("Eq.refl", nat, sides[0], us=[one])))
    rows.append({"thm": dict(name=key, type=ty, value=proof, all=[key], levelParams=[])})
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit("usage: tests/sums.py PLUPLU [LEANCHECKER]")
    binary, oracle = os.path.abspath(sys.argv[1]), sys.argv[2] if len(sys.argv) == 3 else None
    env = dict(os.environ, PLU_STEPS=str(STEPS))
    done = 0
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "sums.ndjson"
        for case in ("variable", "sum", "successor"):
            for plain in (True, False):
                for swap in (False, True):
                    for offsets in ([5, 3], [2, 0, 3], [0, 0], [57343, 1, 1], [57343, 2, 0, 1, 3], [1, 2, 3, 4, 5, 6],
                                    [2**64 - 1, 1, 1], [2**40, 2**41, 2**42], [3, 2**70, 2**64]):
                        small = sum(offsets) < 100
                        quick = small or sum(offsets[1:]) < 100   # for Lean
                        for wrong in (0, 1) if small else (0,):
                            path.write_text(export(case, offsets, sum(offsets) + wrong, plain, swap))
                            p = subprocess.run([binary, "-v", "-j", "1", path], capture_output=True, text=True, env=env, timeout=60)
                            what = f"{case} {offsets} {plain=} {swap=} {wrong=}"
                            if p.returncode != wrong:
                                raise SystemExit(f"{what}: exit {p.returncode}\n{p.stdout}{p.stderr}")
                            if not wrong and ", 0 given up" not in p.stderr:
                                raise SystemExit(f"{what}: not by the fast kernel in {STEPS} steps\n{p.stderr}")
                            if oracle and quick:
                                q = subprocess.run([oracle, "--silent", "--from-export", path], capture_output=True, text=True, timeout=60)
                                if (q.returncode != 0) != bool(wrong):
                                    raise SystemExit(f"{what}: Lean says {q.returncode}\n{q.stdout}{q.stderr}")
                            done += 1
    print(f"{done} sums, all as they should be")


if __name__ == "__main__":
    main()
