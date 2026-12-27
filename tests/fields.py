#!/usr/bin/env python3
"""Fields read by the functions that a structure comes with.

Such a function is a field of its last argument and nothing else, and the fast
kernel reads the field without looking at the function's body. Here the argument
is at hand, stuck, behind definitions, or many thousand such calls deep; the
function gets too few arguments or more than it needs; and there are functions
that only look like one.

Every case comes in two versions, and in the wrong one it is another field.

Run with python3 tests/fields.py ./pluplu [path/to/leanchecker].
The optional oracle must support format 3.2 and --from-export.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from blocks import A, TYPE, File, a
from left_out import app, c, lam, let, pi, v

a2, s, t, S = c("a2"), c("s"), c("t"), c("S")
FN = pi("_", A, A)
DEEP = 2000         # as deep as Lean goes with its usual stack
DEEPER = 100000


def mk(x, y):
    return app(c("S.mk"), x, y)


def field(i, x):
    return ("projof", "S", i, x)


def box(X):
    return app(c("Box"), X)


def pack(X, x):
    return app(c("Box.mk"), X, x)


def val(X, x):
    return app(c("Box.val"), X, x)


def content(x):
    return ("projof", "Box", 0, x)


class Shared(File):
    """Terms may be numbers of rows, so that very deep ones need no recursion."""

    def term(self, t, scope=()):
        return t if isinstance(t, int) else super().term(t, scope)


def start():
    e = Shared()
    e.axiom("a2", A)
    e.axiom("P", pi("x", A, TYPE))
    e.axiom("pr", pi("x", A, app(c("P"), v("x"))))
    e.block([("S", TYPE, [("S.mk", pi("x", A, pi("y", A, S)))])])
    e.block([("Box", pi("X", TYPE, TYPE), [("Box.mk", pi("X", TYPE, pi("x", v("X"), box(v("X")))))])], params=1)
    e.define("S.first", pi("s", S, A), lam("s", S, field(0, v("s"))))
    e.define("S.second", pi("s", S, A), lam("s", S, field(1, v("s"))))
    e.define("Box.val", pi("X", TYPE, pi("s", box(v("X")), v("X"))),
             lam("X", TYPE, lam("s", box(v("X")), content(v("s")))))
    e.axiom("s", S)
    e.axiom("t", S)
    e.axiom("f", FN)
    e.axiom("bf", box(FN))
    e.axiom("bb", box(box(A)))
    e.axiom("ofFn", pi("g", pi("s", S, A), A))
    e.axiom("ofBox", pi("g", pi("s", box(A), A), A))
    e.axiom("ofS", pi("s", S, A))
    e.define("pair", S, mk(a, a2))
    e.define("again", S, c("pair"))
    e.define("made", pi("x", A, S), lam("x", A, mk(v("x"), a2)))
    # A field, but not of the last argument, or not of an argument.
    e.define("ofOuter", pi("s", S, pi("t", S, A)), lam("s", S, lam("t", S, field(0, v("s")))))
    e.define("ofInner", pi("s", S, pi("t", S, A)), lam("s", S, lam("t", S, field(0, v("t")))))
    e.define("byAnother", pi("s", S, A), lam("s", S, first(v("s"))))
    e.define("ofSwapped", pi("s", S, A), lam("s", S, field(0, mk(field(1, v("s")), field(0, v("s"))))))
    e.define("ofAxiom", pi("x", A, A), lam("x", A, field(0, s)))
    return e


def first(x):
    return app(c("S.first"), x)


def second(x):
    return app(c("S.second"), x)


def cases(good):
    """name, left, right: terms of type A, or functions that make them in a file."""
    x, y = (a, a2) if good else (a2, a)
    i, j = (0, 1) if good else (1, 0)
    r = s if good else t
    yield "of a constructor", first(mk(a, a2)), x
    yield "the second", second(mk(a, a2)), y
    yield "of a constant", first(s), field(i, s)
    yield "the second of a constant", second(s), field(j, s)
    yield "of two constants", first(s), first(r)
    yield "of a definition", first(c("pair")), x
    yield "of a definition of a definition", second(c("again")), y
    yield "of a function's result", first(app(c("made"), a)), x
    yield "of a let", let("z", S, mk(a, a2), first(v("z"))), x
    yield "a function, applied", app(val(FN, pack(FN, c("f"))), a), app(c("f"), x)
    yield "a stuck function, applied", app(val(FN, c("bf")), a), app(content(c("bf")), x)
    yield "a stuck function, applied twice", app(val(FN, c("bf")), app(val(FN, c("bf")), a)), \
        app(content(c("bf")), app(content(c("bf")), x))
    yield "of a field", val(A, val(box(A), c("bb"))), content(content(c("bb"))) if good else a
    yield "of a field at hand", val(A, val(box(A), pack(box(A), pack(A, a)))), x
    yield "without an argument", app(c("ofFn"), c("S.first")), app(c("ofFn"), lam("s", S, field(i, v("s"))))
    yield "with one argument of two", app(c("ofBox"), app(c("Box.val"), A)), \
        app(c("ofBox"), lam("s", box(A), content(v("s")) if good else a))
    yield "under a binder", app(c("ofFn"), lam("s", S, first(v("s")))), \
        app(c("ofFn"), c("S.first") if good else c("S.second"))
    yield "all fields", app(c("ofS"), mk(first(s), second(s))), app(c("ofS"), s if good else t)
    yield "fields in order", app(c("ofS"), s), app(c("ofS"), mk(first(s), second(s)) if good else mk(second(s), first(s)))
    yield "of the argument before", app(c("ofOuter"), s, t), field(0, r)
    yield "of the last argument", app(c("ofInner"), t, s), field(0, r)
    yield "by another", app(c("byAnother"), mk(a, a2)), x
    yield "of no argument", app(c("ofSwapped"), s), field(j, s)
    yield "of a constant, whatever the argument", app(c("ofAxiom"), a), field(i, s)
    for how in ("of constructors", "of a constant", "of a constant, by functions"):
        yield "%d deep, %s" % (DEEP, how), nest(DEEP, how, a, False), nest(DEEP, how, x, True)


def nest(n, how, end, plain):
    """x.1.1 ... .1 or the same by calls of Box.val, or with a constructor in every one."""
    def build(e):
        types = [e.term(A)]
        for _ in range(n):
            types.append(e.term(app(c("Box"), types[-1])))
        if how == "of constructors":
            if plain:
                return e.term(end)
            x = e.term(end)
            for _ in range(n):
                x = e.term(val(types[0], pack(types[0], x)))
            return x
        name = "deep" if end == a else "deepOther"
        if name not in e.names:
            e.axiom(name, types[-1])
        x = e.term(c(name))
        for ty in reversed(types[:-1]):
            x = e.term(content(x) if plain and how == "of a constant" else val(ty, x))
        return x
    return build


def export(left, right):
    e = start()
    left, right = (x(e) if callable(x) else x for x in (left, right))
    e.define("test", app(c("P"), left), app(c("pr"), right))
    return e.text()


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else "./pluplu"
    oracle = sys.argv[2] if len(sys.argv) > 2 else None
    env = {key: val for key, val in os.environ.items() if not key.startswith("PLU_")}
    runs = [("alone", {}), ("both kernels", {"PLU_BOTH": "1", "PLU_FAST": "1"}), ("reference kernel", {"PLU_FAST": "0"})]
    wrong = count = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for good in (True, False):
            for name, left, right in cases(good):
                path.write_text(export(left, right))
                got = {}
                if oracle:
                    q = subprocess.run([oracle, "--silent", "--from-export", path], capture_output=True)
                    got["Lean"] = min(q.returncode, 1)
                for how, extra in runs:
                    q = subprocess.run([binary, "-j", "1", "-v", path], capture_output=True, text=True,
                                       env=dict(env, **extra), timeout=60)
                    got[how] = q.returncode
                    if how == "both kernels" and " 0 disagreements," not in q.stderr:
                        got[how] = "disagreement"
                    if how == "alone" and good and " 0 given up" not in q.stderr:
                        got[how] = "given up by the fast kernel"
                count += 1
                off = ["%s: %s" % (how, code) for how, code in got.items() if code != (0 if good else 1)]
                if off:
                    wrong += 1
                    print("WRONG  %s, %s: %s" % (name, "good" if good else "bad", ", ".join(off)))
        # Too deep for a small stack: no answer is as good as the right one.
        for how in ("of constructors", "of a constant", "of a constant, by functions"):
            path.write_text(export(nest(DEEPER, how, a, False), nest(DEEPER, how, a, True)))
            for mb in ("1024", "4"):
                q = subprocess.run([binary, "-j", "1", "--stack-mb", mb, path], capture_output=True, text=True, env=env,
                                   timeout=60)
                count += 1
                if q.returncode not in ((0, 2) if mb == "4" else (0,)):
                    wrong += 1
                    print("WRONG  %d deep, %s, %s MB of stack: %d" % (DEEPER, how, mb, q.returncode))
    print("%d cases, %d wrong" % (count, wrong))
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
