#!/usr/bin/env python3
"""Universe parameters that a declaration uses but does not declare.

The names of parameters belong to the whole file, and equal terms are one row.
So a declaration may use a row that mentions a parameter which only another
declaration declares, and all that a kernel remembers of that row comes from
there. Every case has a declaration before it that uses the same rows and
declares the parameter.

Run with python3 tests/parameters.py ./pluplu [path/to/leanchecker].
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from left_out import Export, app, c, lam, let, pi, v

u, w = ("param", "u"), ("param", "w")


def succ(l):
    return ("succ", l)


def sort(l):
    return ("level", l)


def inst(name, *levels):
    return ("inst", name, levels)


class Levels(Export):
    """Exports whose terms may mention parameters."""
    def __init__(self):
        super().__init__()
        self.levels = {0: 0, 1: 1}

    def level(self, l):
        if l not in self.levels:
            if l[0] == "param":
                data = {"param": self.name(l[1])}
            elif l[0] == "succ":
                data = {"succ": self.level(l[1])}
            else:
                data = {l[0]: [self.level(l[1]), self.level(l[2])]}
            self.levels[l] = len(self.levels)
            self.rows.append({"il": self.levels[l], **data})
        return self.levels[l]

    def term(self, t, scope=()):
        if t[0] == "level":
            return self.row("sort", self.level(t[1]))
        if t[0] == "inst":
            return self.row("const", dict(name=self.name(t[1]), us=[self.level(l) for l in t[2]]))
        return super().term(t, scope)

    def declare(self, kind, name, params, ty, value=None):
        n, ps, ty = self.name(name), [self.name(p) for p in params], self.term(ty)
        if kind == "axiom":
            self.rows.append({kind: dict(name=n, type=ty, levelParams=ps, isUnsafe=False)})
        elif kind == "inductive":   # a proposition with one constructor, whose type is `value`
            mk = self.name(name + ".mk")
            self.rows.append({kind: {
                "types": [dict(all=[n], ctors=[mk], hasEta=False, hasLargeElim=False, hasProjections=False, isImpredicative=True,
                               isK=False, isRec=False, isUnsafe=False, levelParams=ps, name=n, numIndices=0, numNested=0,
                               numParams=0, type=ty)],
                "ctors": [dict(cidx=0, induct=n, isUnsafe=False, levelParams=ps, name=mk, numFields=1, numParams=0,
                               type=self.term(value))],
                "recs": []}})
        else:
            d = dict(name=n, type=ty, value=self.term(value), all=[n], levelParams=ps)
            if kind == "def":
                d.update(hints="abbrev", safety="safe")
            elif kind == "opaque":
                d.update(isUnsafe=False)
            self.rows.append({kind: d})


A, a, P, h = c("A"), c("a"), c("P"), c("h")
PROP, TYPE = sort(0), sort(1)
Sw, Sw1 = sort(w), sort(succ(w))

# name: kind, type, value; all of them mention w and no other parameter
CASES = {
    "type and value": ("def", Sw1, Sw),
    "argument that is not used": ("def", A, app(lam("_", Sw1, a), Sw)),
    "proof, argument that is not used": ("thm", P, app(lam("_", Sw1, h), Sw)),
    "opaque, argument that is not used": ("opaque", A, app(lam("_", Sw1, a), Sw)),
    "let that is not used": ("def", A, let("x", Sw1, Sw, a)),
    "domain that is not used": ("def", pi("_", Sw, A), lam("_", Sw, a)),
    "domain in the value only": ("def", A, app(lam("f", pi("X", TYPE, TYPE), a), lam("X", TYPE, app(lam("_", Sw1, v("X")), Sw)))),
    "level of a constant": ("def", pi("X", Sw, Sw), inst("same", w)),
    "level of a constant that is not used": ("def", A, app(lam("_", pi("X", Sw, Sw), a), inst("same", w))),
    "inside a larger level": ("def", sort(succ(("max", w, 1))), sort(("max", w, 1))),
    "level that is always 0": ("def", TYPE, sort(("imax", w, 0))),
    "axiom": ("axiom", pi("_", Sw, A), None),
    "constructor": ("inductive", PROP, pi("_", pi("_", Sw, P), c("test"))),
}


def export(kind, ty, value, params):
    e = Levels()
    e.declare("axiom", "A", [], TYPE)
    e.declare("axiom", "a", [], A)
    e.declare("axiom", "P", [], PROP)
    e.declare("axiom", "h", [], P)
    e.declare("def", "same", ["u"], pi("X", sort(u), sort(u)), lam("X", sort(u), v("X")))
    if kind == "inductive":   # its constructor has to name it, with its own levels
        def named(t, n, ls):
            return inst(n, *ls) if t == c("test") else tuple(named(x, n, ls) if isinstance(x, tuple) else x for x in t)
        e.declare(kind, "warm", ["w"], ty, named(value, "warm", [w]))
        value = named(value, "test", [("param", p) for p in params])
    else:
        e.declare(kind, "warm", ["w"], ty, value)
    e.declare(kind, "test", params, ty, value)
    return e.text()


def swapped(good):
    """Two parameters, and a constant that is given them the wrong way round."""
    e = Levels()
    e.declare("def", "first", ["u", "w"], sort(succ(u)), sort(u))
    e.declare("def", "warm", ["u", "w"], sort(succ(u)), inst("first", u, w))
    e.declare("def", "test", ["u", "w"], sort(succ(w)), inst("first", *((w, u) if good else (u, w))))
    return e.text()


def cases():
    for label, (kind, ty, value) in CASES.items():
        for params, good in ((["w"], True), (["u", "w"], True), ([], False), (["u"], False), (["w", "w"], False)):
            yield f"{label}, declares {params}", export(kind, ty, value, params), good
    for good in (True, False):
        yield f"two parameters, {'as they should be' if good else 'the wrong way round'}", swapped(good), good


def main():
    binary, oracle = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    n = bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.ndjson"
        for label, text, good in cases():
            path.write_text(text)
            runs = [([binary, "-j", "1", path], {}), ([binary, "-j", "1", path], {"PLU_FAST": "0"}),
                    ([binary, "-j", "1", path], {"PLU_BOTH": "1"}), ([binary, "-j", "4", path], {"PLU_LARGE": "0"}),
                    ([binary, "-j", "4", path], {"PLU_COLD": "2", "PLU_CHUNK": "400"})]
            if oracle:
                runs.append(([oracle, "--silent", "--from-export", path], {}))
            for cmd, extra in runs:
                q = subprocess.run(cmd, capture_output=True, text=True, env=dict(env, **extra), timeout=60)
                n += 1
                if q.returncode != int(not good):
                    bad += 1
                    print(f"WRONG {label}: {Path(cmd[0]).name} {extra} returned {q.returncode}\n{(q.stdout + q.stderr)[-400:]}")
    print(f"{n} runs, {bad} wrong")
    sys.exit(bad != 0)


if __name__ == "__main__":
    main()
