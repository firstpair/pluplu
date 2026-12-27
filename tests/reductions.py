#!/usr/bin/env python3
"""Check both kernels on function iteration and list operations.

Run with python3 tests/reductions.py ./pluplu [path/to/leanchecker].
Each assertion has a companion that must be rejected.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def export(case, wrong):
    # Keep the original prelude up to the definition under test. Change
    # the specified definition without changing its name or type.
    source = Path(".data/arena/bad/perf/ite-taken-branch-bad.ndjson")
    rows, names, terms = [], [""], []
    stop = case.removeprefix("replace ") if case.startswith("replace ") else "List.set"
    for line in source.open():
        r = json.loads(line)
        rows.append(r)
        if "in" in r:
            part = r.get("str", r.get("num"))
            names.append((names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip("."))
        if "ie" in r:
            terms.append(r)
        if "def" in r and names[r["def"]["name"]] == stop:
            if case.startswith("replace "):
                d = r["def"]
                if stop == "List.get":
                    rows[-1] = {"axiom": dict(name=d["name"], type=d["type"],
                                              levelParams=d["levelParams"], isUnsafe=False)}
                else:
                    # Return zero for length and leave the list unchanged for set and concat.
                    arity = {"List.length": 2, "List.concat": 3, "List.set": 4}[stop]
                    t = d["value"]
                    for _ in range(arity - 1):
                        t = terms[t]["lam"]["body"]
                    key = {"natVal": "0"} if arity == 2 else {"bvar": arity - 2}
                    terms[t]["lam"]["body"] = next(e["ie"] for e in terms[:t] if key.items() <= e.items())
            break
    one = next(r["il"] for r in rows if r.get("succ") == 0)

    def expr(**fields):
        t = dict(ie=len(terms), **fields)
        terms.append(t)
        rows.append(t)
        return t["ie"]

    def apply(f, *args):
        for a in args:
            f = expr(app=dict(fn=f, arg=a))
        return f

    def call(name, *args, us=()):
        return apply(expr(const=dict(name=names.index(name), us=us)), *args)

    def lit(n):
        return expr(natVal=str(n))

    def name(s):
        rows.append({"in": len(names), "str": dict(pre=0, str=s)})
        names.append(s)
        return len(names) - 1

    nat = call("Nat")
    result_type = nat
    if case.startswith("iterate"):
        def binder(ty, body, kind="lam"):
            return expr(**{kind: dict(type=ty, body=body, name=0, binderInfo="default")})

        x, f = expr(bvar=0), expr(bvar=1)
        fn = binder(nat, nat, "forallE")
        offset = 2**63 if case == "iterate overflow" else 3
        step = apply(f, x)
        if case != "iterate once":
            step = apply(f, step)
        base = call("Nat.add", x, lit(offset))
        if case == "iterate dependent":
            base = call("Nat.add", x, x)
        if case == "iterate nonlinear":
            base = call("Nat.add", call("Nat.mul", x, x), lit(offset))
        rec = call("Nat.rec", binder(nat, fn), binder(nat, base),
                   binder(nat, binder(fn, binder(nat, step))), lit(2), lit(2), us=[one])
        expected = 2
        for _ in range(1 if case == "iterate once" else 4):
            if case == "iterate dependent":
                expected *= 2
            else:
                expected = (expected**2 if case == "iterate nonlinear" else expected) + offset
        lhs = rec
        # Try the wrapped sum, a constant offset guessed from f(0), or
        # the value computed by mistakenly doubling a single application.
        trap = {"iterate overflow": 2, "iterate dependent": 2, "iterate": 13}.get(case, 14)
        rhs = lit(trap if wrong else expected)
    else:
        def ls(op, *args):
            return call("List." + op, nat, *args, us=[0])

        xs = ls("cons", lit(7), ls("cons", lit(4), ls("nil")))
        if stop in ("List.set", "List.concat") and case.startswith("replace "):
            lhs = ls("set", xs, lit(1), lit(9)) if stop == "List.set" else ls("concat", xs, lit(9))
            rhs = xs if not wrong else ls("nil")
            result_type = call("List", nat, us=[0])
        elif stop == "List.length":
            lhs, rhs = ls("length", xs), lit(2 if wrong else 0)
        else:
            if case == "lists":
                xs = ls("set", ls("concat", xs, lit(5)), lit(1), lit(9))
            i = lit(1)
            n = ls("length", xs)
            rows.append({"axiom": dict(type=call("Nat.lt", i, n), name=name("bound"),
                                       levelParams=[], isUnsafe=False)})
            lhs = ls("get", xs, call("Fin.mk", n, i, call("bound")))
            rhs = lit(4) if wrong else (lhs if stop == "List.get" else lit(9))

    ty = call("Eq", result_type, lhs, rhs, us=[one])
    val = call("Eq.refl", result_type, rhs, us=[one])
    key = name("reductionTest")
    rows.append({"thm": dict(name=key, type=ty, value=val, levelParams=[], all=[key])})
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def main():
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for case in ("iterate", "iterate nonlinear", "iterate dependent", "iterate once", "iterate overflow",
                     "lists",
                     "replace List.length", "replace List.set", "replace List.concat", "replace List.get"):
            for wrong in (False, True):
                path.write_text(export(case, wrong))
                commands = [[sys.argv[1], "-v", "-j", "1", path]]
                if len(sys.argv) > 2:
                    commands.insert(0, [sys.argv[2], "--silent", "--from-export", path])
                for cmd in commands:
                    p = subprocess.run(cmd, env=dict(env, PLU_BOTH="1"), text=True, capture_output=True, timeout=30)
                    if p.returncode != int(wrong) or ("-v" in cmd and " 0 disagreements," not in p.stderr):
                        raise SystemExit(f"{case} {wrong=} {cmd} got {p.returncode}\n{p.stdout}\n{p.stderr}")
                print("ok", case, wrong, flush=True)


if __name__ == "__main__":
    main()
