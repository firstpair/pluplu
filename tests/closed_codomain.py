#!/usr/bin/env python3
"""Exercise checked lambda applications with closed and dependent result types.

Run with python3 tests/closed_codomain.py ./pluplu [path/to/leanchecker].
The optional oracle must support format 3.2 and --from-export.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def export(case):
    rows = [{"meta": {"format": {"version": "3.2.0"}}}, {"il": 1, "succ": 0}]
    for i, name in enumerate(["A", "B", "a", "b", "pick", "warm", "test"], 1):
        rows.append({"in": i, "str": {"pre": 0, "str": name}})

    next_id = 0

    def expr(kind, data):
        nonlocal next_id
        rows.append({"ie": next_id, kind: data})
        next_id += 1
        return next_id - 1

    def binder(kind, domain, body):
        return expr(kind, dict(name=0, binderInfo="default", type=domain, body=body))

    def app(fn, arg):
        return expr("app", dict(fn=fn, arg=arg))

    def axiom(name, ty):
        rows.append({"axiom": dict(name=name, type=ty, levelParams=[], isUnsafe=False)})
        return expr("const", dict(name=name, us=[]))

    def define(name, ty, value):
        rows.append({"def": dict(name=name, type=ty, value=value, all=[name],
                                 hints="abbrev", levelParams=[], safety="safe")})

    type0 = expr("sort", 1)
    var = expr("bvar", 0)
    A, B = axiom(1, type0), axiom(2, type0)
    a, b = axiom(3, A), axiom(4, B)
    ident = binder("lam", A, var)
    if case.startswith("shared"):
        # Identical lambdas can be checked once only when both domains agree.
        fn = binder("forallE", A, A)
        other = binder("forallE", B, B) if case == "shared different domains" else fn
        combine = axiom(5, binder("forallE", fn, binder("forallE", other, A)))
        bad = binder("lam", A, b)
        left = bad if case == "shared invalid body" else ident
        right = bad if case == "shared different arguments" else left
        define(6, fn, ident)
        define(7, A, app(app(combine, left), right))
        return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)
    multi = case in ("three arguments", "bad middle", "bad last")
    # Either (X : Type) → X → B → X or (X : Type) → X.
    result = binder("forallE", var, binder("forallE", B, expr("bvar", 2))) if multi else var
    pick = axiom(5, binder("forallE", type0, result))
    if multi:
        # Leave a residual Pi in the first declaration and saturate in the next.
        define(6, binder("forallE", B, A), app(app(pick, A), a))
        partial = app(app(pick, A), b if case == "bad middle" else a)
        define(7, A, app(partial, a if case == "bad last" else b))
    elif case == "exposed function":
        # The next domain only becomes visible once we instantiate X.
        fun_ty = binder("forallE", B, A)
        define(6, fun_ty, app(pick, fun_ty))
        define(7, A, app(app(pick, fun_ty), b))
    elif case in ("identity", "wrong argument", "wrong result"):
        define(6, A, app(ident, a))
        arg = b if case == "wrong argument" else app(ident, a)
        define(7, B if case == "wrong result" else A, app(ident, arg))
    elif case.startswith("wide"):
        # Under X : Type and 70 intervening binders, apply a function of
        # Y : Type to X. The inner function returns a Y and ignores an X.
        # Requiring a Y instead of an X would work only after substitution.
        outer = expr("bvar", 72 if case == "wide loose variable" else 71)
        domain = var if case == "wide invalid generic body" else outer
        inner = binder("lam", domain, app(pick, expr("bvar", 1)))
        fn = binder("lam", type0, app(inner, app(pick, outer)))
        body = app(fn, b if case == "wide wrong argument" else expr("bvar", 70))
        for _ in range(70):
            body = app(binder("lam", A, body), a)
        fn = binder("lam", type0, body)
        define(6, A, app(fn, A))
        define(7, A if case == "wide wrong result" else B, app(fn, B))
    elif case == "invalid generic body":
        # (fun X : Type => (fun x : A => x) (pick X)) A
        # Checking only the body after applying it to A would miss the error.
        bad = binder("lam", type0, app(ident, app(pick, var)))
        define(7, A, app(bad, A))
    else:
        # The inner identity's type mentions the outer X, not its own local.
        inner = binder("lam", var, var)
        fn = binder("lam", type0, app(inner, app(pick, var)))
        define(6, A, app(fn, A))
        define(7, B if case == "dependent" else A, app(fn, B))
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def check(cmd, case, expected, env, both=False):
    p = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=30)
    ok = p.returncode == expected
    if both:
        ok = ok and " 0 disagreements," in p.stderr
        if expected == 0:
            ok = ok and " 7 by both," in p.stderr
    if not ok:
        raise SystemExit(f"{case} {cmd}: expected {expected}, got {p.returncode}\n{p.stderr}")


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else "./pluplu"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        good = ("identity", "dependent", "three arguments", "exposed function",
                "wide dependent", "shared arguments")
        bad = ("wrong argument", "wrong result", "invalid generic body",
               "wrong dependent result", "bad middle", "bad last", "wide invalid generic body",
               "wide wrong argument", "wide wrong result", "wide loose variable",
               "shared different domains", "shared invalid body", "shared different arguments")
        for case in good + bad:
            expected = 0 if case in good else 1
            path.write_text(export(case))
            if len(sys.argv) > 2:
                check([sys.argv[2], "--silent", "--from-export", path], case, expected, env)
            for extra in ({}, {"PLU_VALUES": "1"}):
                check([binary, "-j", "1", path], case, expected,
                      dict(env, PLU_BOTH="1", PLU_FAST="1", **extra), both=True)
            print("ok", case)

    # Bound allocated values, or the steps taken, rather than elapsed time so a
    # slow runner can still catch quadratic re-inference. A fallback would hide
    # the regression.
    for case, count, limit in [("beta-ladder", 8, dict(PLU_STEPS="50000")),
                               ("app-lam", 16, dict(PLU_VALUE_CAP="50000"))]:
        path = Path(".data/arena/good/perf") / (case + ".ndjson")
        if not path.exists():
            print(f"skip {case} (Arena data unavailable)")
            continue
        p = subprocess.run([binary, "-j", "1", "-v", path], capture_output=True,
                           env=dict(env, PLU_FAST="1", **limit), text=True, timeout=30)
        if p.returncode or f"fast kernel: {count} accepted, 0 given up" not in p.stderr:
            raise SystemExit(f"{case} missed its budget\n{p.stderr}")
        print(f"ok {case} within {limit}")


if __name__ == "__main__":
    main()
