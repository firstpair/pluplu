#!/usr/bin/env python3
"""Matching Pi and lambda prefixes. Run with python3 tests/decl_prefix.py ./pluplu [path/to/leanchecker]."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from left_out import A, B, TYPE, Export, P, a, app, b, c, lam, p, pi, v


def export(ty, body, theorem=False):
    e = Export()
    e.axiom("A", TYPE)
    e.axiom("B", TYPE)
    e.axiom("a", A)
    e.axiom("b", B)
    e.axiom("P", pi("x", A, TYPE))
    e.axiom("p", pi("x", A, P(v("x"))))
    e.define("Alias", TYPE, A)
    e.define("warm", pi("x", A, P(v("x"))), lam("x", A, p(v("x"))))
    if theorem:
        n = e.name("test")
        e.rows.append({"thm": dict(name=n, type=e.term(ty), value=e.term(body), levelParams=[], all=[n])})
    else:
        e.define("test", ty, body)
    return e.text()


def cases(good):
    x, y = v("x"), v("y")
    # Both results reduce to the P x checked in warm. The erased argument
    # must itself have type A. Run on one worker to keep that earlier check.
    residual = app(lam("_", A, P(x)), a if good else b)
    yield "erased argument in result", export(pi("x", A, residual), lam("x", A, p(x)))

    ty = pi("x", A, pi("y", residual, P(x)))
    yield "erased argument in used domain", export(ty, lam("x", A, lam("y", residual, y)))

    # Identical domains must be types even when neither body uses y.
    for label, dom in [("erased argument in domain", residual), ("unused domain", P(x) if good else p(x))]:
        yield label, export(pi("x", A, pi("y", dom, A)), lam("x", A, lam("y", dom, a)))

    yield "only value uses x", export(pi("x", A, A), lam("x", A, x if good else b))
    yield "only type uses x", export(pi("x", A, app(lam("_", A, A), x)), lam("x", A, a if good else b))
    ty = pi("x", A, pi("y", A, P(x)))
    yield "distinct locals", export(ty, lam("x", A, lam("y", A, p(x if good else y))))
    yield "different domain rows", export(ty, lam("x", A, lam("y", c("Alias") if good else B, p(x))))

    # The domain rows refer to different universe levels in the negative case.
    prop = ("sort", 0)
    yield "different levels", export(pi("X", TYPE, A), lam("X", TYPE if good else prop, a))

    # Both bodies have the stated type. Only the first type is a proposition.
    sort = ("sort", 0) if good else TYPE
    ty = pi("X", sort, pi("x", v("X"), v("X")))
    yield "theorem sort", export(ty, lam("X", sort, lam("x", v("X"), x)), theorem=True)


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else "./pluplu"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        runs = [([binary, "-j", "1", path], {}), ([binary, "-j", "1", path], {"PLU_BOTH": "1"})]
        if len(sys.argv) > 2:
            runs.insert(0, ([sys.argv[2], "--silent", "--from-export", path], {}))
        for good in (True, False):
            for label, text in cases(good):
                path.write_text(text)
                for cmd, extra in runs:
                    q = subprocess.run(cmd, capture_output=True, text=True, env=dict(env, **extra), timeout=30)
                    if q.returncode != int(not good) or (extra and " 0 disagreements," not in q.stderr):
                        raise SystemExit(f"{label} good={good} {cmd} {extra} returned {q.returncode}\n{q.stderr}")
                    if extra and good and " 9 by both," not in q.stderr:
                        raise SystemExit(f"{label} missed the fast path\n{q.stderr}")
                print("ok", label, "accepted" if good else "rejected")


if __name__ == "__main__":
    main()
