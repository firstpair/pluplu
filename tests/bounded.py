#!/usr/bin/env python3
"""Paired proofs for bounded decisions and sums with open operands.

Run with python3 tests/bounded.py ./pluplu [path/to/leanchecker].
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


BALL = "Nat.decidableBallLT"
SOURCE = Path(".data/arena/good/perf/magma-list-deep-n21.ndjson")


def example(case, want, opaque=False):
    rows, names, terms = [], [""], []
    for line in SOURCE.read_text().splitlines():
        r = json.loads(line)
        rows.append(r)
        if "in" in r:
            part = r.get("num", r.get("str"))
            names.append((names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip("."))
        if "ie" in r:
            terms.append(r)
        if "def" in r and names[r["def"]["name"]] == BALL:
            if opaque:
                d = r["def"]
                rows[-1] = {"axiom": dict(name=d["name"], type=d["type"], levelParams=[], isUnsafe=False)}
            break
    one = next(r["il"] for r in rows if r.get("succ") == 0)

    def expr(**fields):
        term = dict(ie=len(terms), **fields)
        terms.append(term)
        rows.append(term)
        return term["ie"]

    def binder(kind, domain, body):
        return expr(**{kind: dict(name=0, binderInfo="default", type=domain, body=body)})

    def call(name, *args, us=()):
        f = expr(const=dict(name=names.index(name), us=us))
        for a in args:
            f = expr(app=dict(fn=f, arg=a))
        return f

    def declare(name, ty, value):
        key = len(names)
        names.append(name)
        rows.append({"in": key, "str": dict(pre=0, str=name)})
        rows.append({"def": dict(name=key, type=ty, value=value, all=[key],
                                 levelParams=[], safety="safe", hints="abbrev")})

    def lit(n):
        return expr(natVal=str(n))

    nat, var = call("Nat"), expr(bvar=0)
    if case == "sum":
        # An open sum with a nonzero summand between two runs of zeros.
        declare("ignore", binder("forallE", nat, nat), binder("lam", nat, lit(0)))
        addend = call("ignore", var)
        lhs = var
        for i in range(16):
            lhs = call("Nat.add", lhs, lit(1) if i == 7 else addend)
        rhs = call("Nat.add", var, lit(int(want)))
        ty = binder("forallE", nat, call("Eq", nat, lhs, rhs, us=[one]))
        val = binder("lam", nat, call("Eq.refl", nat, rhs, us=[one]))
    else:
        # H : (i : Nat) -> i < n -> Decidable (P i h).
        size, op, a, b, relation, target = case
        n = lit(size)
        bound = call("Nat.lt", var, n)
        nested = "j" in (a, b, target)
        index = expr(bvar=3 if nested else 1)

        def arg(x):
            if x == "i":
                return index
            return expr(bvar=1) if x == "j" else lit(x)

        def bind(body, kind="lam"):
            return binder(kind, nat, binder(kind, bound, body))

        lhs = call("Nat." + op, arg(a), arg(b)) if op else arg(a)
        rhs = arg(target)
        if relation == "le":
            prop, h = call("Nat.le", lhs, rhs), call("Nat.decLe", lhs, rhs)
        else:
            prop, h = call("Eq", nat, lhs, rhs, us=[one]), call("Nat.decEq", lhs, rhs)
        if nested:
            h = call(BALL, n, bind(prop), bind(h))
            prop = bind(prop, "forallE")
        inst = call(BALL, n, bind(prop), bind(h))
        actual = call("Decidable.decide", bind(prop, "forallE"), inst)
        boolean, expected = call("Bool"), call("Bool.true" if want else "Bool.false")
        ty = call("Eq", boolean, actual, expected, us=[one])
        val = call("Eq.refl", boolean, expected, us=[one])
    declare("probe", ty, val)
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def main():
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    cases = [
        ("sum", True),
        ((0, "", "i", 0, "eq", 3), True),
        ((1, "", "i", 0, "eq", 0), True),
        ((6, "mul", "i", 0, "eq", 0), True),
        ((6, "mul", 0, "i", "eq", 0), True),
        ((6, "sub", "i", 5, "eq", 0), True),
        ((6, "sub", "i", 4, "eq", 0), False),
        ((6, "mod", "i", 1, "eq", 0), True),
        ((6, "mod", "i", 0, "eq", 0), False),
        ((6, "div", "i", 0, "eq", 0), True),
        ((6, "div", "i", 6, "eq", 0), True),
        ((6, "div", "i", 5, "eq", 0), False),
        ((6, "", "i", 0, "eq", 6), False),
        ((6, "", "i", 0, "eq", "i"), True),
        # Equal bounds do not make two independently bound indices equal.
        ((6, "", "i", 0, "eq", "j"), False),
        ((6, "", "i", 0, "le", "j"), False),
        ((6, "mul", "i", 0, "le", "j"), True),
        ((6, "", "i", 0, "le", 5), True),
        ((6, "", "i", 0, "le", 4), False),
        ((6, "", 6, 0, "le", "i"), False),
        ((6, "mul", 0, "i", "eq", 0), None),  # same name and type, no definition
    ]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "bounded.ndjson"
        for case, answer in cases:
            for want in (True, False):
                path.write_text(example(case, want, opaque=answer is None))
                cmds = [[sys.argv[1], "-v", "-j", "1", path]]
                if len(sys.argv) > 2:
                    cmds.insert(0, [sys.argv[2], "--silent", "--from-export", path])
                for cmd in cmds:
                    p = subprocess.run(cmd, capture_output=True, text=True, timeout=45, env=dict(env, PLU_BOTH="1"))
                    if p.returncode != int(want != answer):
                        raise SystemExit(f"{case} {want=} {cmd} got {p.returncode}\n{p.stdout}\n{p.stderr}")
                    if "-v" in cmd:
                        if " 0 disagreements," not in p.stderr or (" ballLT" in p.stderr) != (answer is not None):
                            raise SystemExit(p.stderr)
        print(len(cases) * 2, "cases matched")


if __name__ == "__main__":
    main()
