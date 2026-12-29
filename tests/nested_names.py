#!/usr/bin/env python3
"""Nested types whose parameters differ in nothing but the name of a binder.

usage: nested_names.py BINARY [ROUNDS [LEANCHECKER [LEANCHECKER_31]]]

T.mk : L P -> L Q -> T needs one auxiliary type if P and Q are the same, and else
two. Lean 4.38 compares them with the names of their binders, Lean 4.37 without.
The block states its recursors one way or the other, so one of the two files is
wrong. An export says after each `let` what its variable is called, but PluPlu
puts these names together only when it has read the whole file.

The optional oracles must have --from-export, for format 3.2 and for 3.1.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from left_out import TYPE, app, c, lam, let, pi, v
from many import FLAGS, U, File, binders

WAYS = [{}, {"PLU_FAST": "0"}, {"PLU_BOTH": "1"}, {"PLU_COLD": "0"}, {"PLU_COLD": "1", "PLU_CHUNK": "500"}, {"PLU_COLD": "3", "PLU_CHUNK": "1000"}]
WAYS += [{"PLU_COLD": "2", "PLU_CHUNK": n} for n in ("120", "300", "1000", "3000")]
WAYS += [{"PLU_COLD": "2", "PLU_CHUNK": "300", "PLU_BOTH": "1"}, {"PLU_COLD": "2", "PLU_CHUNK": "300", "PLU_PARTS": "1"}]
OLD_FLAGS = dict(isRec=False, isReflexive=False, isUnsafe=False, levelParams=[], numIndices=0, numParams=0, numNested=0)


class Named(File):
    """A binder called n_x really has the name n_x; one called n_x' has another id for the same name."""

    def __init__(self, version):
        super().__init__(1, True)
        self.rows[0]["meta"]["format"]["version"] = version
        self.old = version == "3.1.0"
        self.twins = {}

    def binder(self, s):
        if not s.endswith("'"): return self.name(s)
        if s not in self.twins:
            self.name(s[:-1])
            self.twins[s] = self.name(s)          # takes an id, and the row says the other spelling
            self.rows[-1]["str"]["str"] = s[:-1]
        return self.twins[s]

    def term(self, t, scope=()):
        if t[0] in ("lam", "forallE", "letE") and t[1].startswith("n_"):
            inner = (t[1],) + scope
            if t[0] == "letE":
                return self.row("letE", dict(name=self.binder(t[1]), type=self.term(t[2], scope), value=self.term(t[3], scope),
                                             body=self.term(t[4], inner), nondep=False))
            return self.row(t[0], dict(name=self.binder(t[1]), binderInfo="default", type=self.term(t[2], scope), body=self.term(t[3], inner)))
        return super().term(t, scope)

    def flags(self, **more):
        return {**(OLD_FLAGS if self.old else FLAGS), **{k: x for k, x in more.items() if not self.old or k in OLD_FLAGS}}


def make(version, P, stated):
    """T.mk : L P_0 -> L P_1 -> T, stated with one auxiliary type or with two"""
    f = Named(version)
    T, A = c("T"), v("A")
    ty, cty = f.term(pi("A", TYPE, TYPE)), f.term(pi("A", TYPE, pi("x", A, app(c("L"), A))))
    bs = [("A", TYPE), ("M", pi("x", app(c("L"), A), U)), ("m", pi("x", A, app(v("M"), app(c("L.mk"), A, v("x")))))]
    rty = f.term(binders(pi, bs + [("x", app(c("L"), A))], app(v("M"), v("x"))))
    rhs = f.term(binders(lam, bs + [("x", A)], app(v("m"), v("x"))))
    name, mk, rec = f.name("L"), f.name("L.mk"), f.name("L.rec")
    f.rows.append({"inductive": {
        "types": [{**f.flags(hasEta=True, hasProjections=True, numParams=1), "all": [name], "ctors": [mk], "name": name, "type": ty}],
        "ctors": [dict(cidx=0, induct=name, isUnsafe=False, levelParams=[], name=mk, numFields=1, numParams=1, type=cty)],
        "recs": [dict(all=[name], isUnsafe=False, k=False, levelParams=[f.name("u")], name=rec, numIndices=0, numMinors=1, numMotives=1,
                      numParams=1, type=rty, rules=[dict(ctor=mk, nfields=1, rhs=rhs)])]}})
    aux = [min(i, stated - 1) for i in range(2)]       # the auxiliary type of each field
    n = 1 + stated
    types = [T] + [app(c("L"), P[i]) for i in range(stated)]
    fields = [("x%d" % i, app(c("L"), P[i])) for i in range(2)]
    ihs = [("h%d" % i, app(v("M%d" % (1 + aux[i])), v("x%d" % i))) for i in range(2)]
    bs = [("M%d" % i, pi("x", types[i], U)) for i in range(n)]
    bs += [("m0", binders(pi, fields + ihs, app(v("M0"), app(c("T.mk"), v("x0"), v("x1")))))]
    bs += [("m%d" % i, pi("x", P[i - 1], pi("h", app(v("M0"), v("x")), app(v("M%d" % i), app(c("L.mk"), P[i - 1], v("x")))))) for i in range(1, n)]
    names = ["T.rec"] + ["T.rec_%d" % i for i in range(1, n)]
    rec = lambda i, x: app(("rec", names[i]), *([v(b) for b, _ in bs] + [x]))
    rules = [("T.mk", 2, binders(lam, bs + fields, app(v("m0"), v("x0"), v("x1"), *[rec(1 + aux[i], v("x%d" % i)) for i in range(2)])))]
    rules += [("L.mk", 1, binders(lam, bs + [("x", P[i - 1])], app(v("m%d" % i), v("x"), rec(0, v("x"))))) for i in range(1, n)]
    plain = f.term
    f.term = lambda t, scope=(): f.const(t[1], 2) if t[0] == "rec" else plain(t, scope)
    f.block(["T"], [("T.mk", "T", binders(pi, fields, T), 2)],
            [(names[i], binders(pi, bs + [("t", types[i])], app(v("M%d" % i), v("t"))), n, n, [rules[i]]) for i in range(n)],
            isRec=True, numNested=stated)
    if f.old: f.rows[-1]["inductive"]["types"][0] = {**f.flags(isRec=True, numNested=stated),
                                                     **{k: x for k, x in f.rows[-1]["inductive"]["types"][0].items() if k in ("all", "ctors", "name", "type")}}
    f.define("after", TYPE, T)
    return f.text()


def main():
    binary = os.path.abspath(sys.argv[1])
    rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    oracles = {"3.2.0": sys.argv[3] if len(sys.argv) > 3 else "", "3.1.0": sys.argv[4] if len(sys.argv) > 4 else ""}
    N, T = c("T0"), c("T")
    makers = {"let": lambda x: let(x, TYPE, N, T), "lambda": lambda x: app(lam(x, TYPE, T), N), "function type": lambda x: app(lam("y", TYPE, T), pi(x, N, N)),
              "let in a lambda": lambda x: app(lam("y", TYPE, let(x, TYPE, v("y"), T)), N)}
    runs = wrong = 0
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "names.ndjson"
        for version in ("3.2.0", "3.1.0"):
            for kind, of in makers.items():
                for pair in (("n_y", "n_y"), ("n_y", "n_z"), ("n_y", "n_y'")):
                    for stated in (1, 2):
                        two = version == "3.2.0" and pair == ("n_y", "n_z")
                        right = stated == (2 if two else 1)
                        path.write_text(make(version, [of(x) for x in pair], stated))
                        got = {}
                        for i, way in enumerate(WAYS):
                            for _ in range(rounds):
                                r = subprocess.run([binary, "-j", "4", path], env={**os.environ, **way}, capture_output=True, timeout=60)
                                got.setdefault(" ".join("%s=%s" % x for x in way.items()), set()).add(r.returncode)
                                runs += 1
                        if oracles[version]:
                            r = subprocess.run([oracles[version], "--silent", "--from-export", path], capture_output=True, timeout=60)
                            got["Lean"] = {int(r.returncode != 0)}
                            runs += 1
                        # Lean 4.37 might not have minded: PluPlu may decline, but not accept.
                        good = [{0}] if right else [{1}] if version == "3.2.0" else [{1}, {2}]
                        bad = {w: g for w, g in got.items() if g not in good}
                        wrong += len(bad)
                        if bad: print("WRONG: %s, %s, names %s, %d stated, %s:" % (version, kind, pair, stated, "right" if right else "wrong"), bad)
    print("%d runs, %d wrong" % (runs, wrong))
    return wrong != 0


if __name__ == "__main__":
    sys.exit(main())
