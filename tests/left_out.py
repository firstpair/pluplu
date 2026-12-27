#!/usr/bin/env python3
"""Terms whose value does not show all of the term.

The fast kernel remembers which values came from checked terms, and does not
check an argument again whose value it knows. That is right only if the value
shows everything the argument says. A function put to an argument that it does
not use, a let, or a field of a constructor's application leaves something out,
and what is left out may be ill-typed.

Every case comes in two versions that differ only in the part left out. Both
are preceded by definitions that make the values known.

Run with python3 tests/left_out.py ./pluplu [path/to/leanchecker].
The optional oracle must support format 3.2 and --from-export.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


# ---- terms with named variables
def c(name):
    return ("c", name)


def v(name):
    return ("v", name)


def app(f, *args):
    for a in args:
        f = ("app", f, a)
    return f


def lam(x, ty, body):
    return ("lam", x, ty, body)


def pi(x, ty, body):
    return ("forallE", x, ty, body)


def let(x, ty, value, body):
    return ("letE", x, ty, value, body)


def proj(i, s, of="S"):
    return ("proj", i, s, of)


TYPE = ("sort", 1)


class Export:
    def __init__(self):
        self.rows = [{"meta": {"format": {"version": "3.2.0"}}}, {"il": 1, "succ": 0}]
        self.names = {}
        self.terms = {}

    def name(self, s):
        if s == "":
            return 0
        if s not in self.names:
            pre, _, last = s.rpartition(".")
            p = self.name(pre)
            self.names[s] = len(self.names) + 1
            self.rows.append({"in": self.names[s], "str": {"pre": p, "str": last}})
        return self.names[s]

    def row(self, kind, data):
        key = json.dumps([kind, data], sort_keys=True)
        if key not in self.terms:
            self.terms[key] = len(self.terms)
            self.rows.append({"ie": self.terms[key], kind: data})
        return self.terms[key]

    def term(self, t, scope=()):
        k = t[0]
        if k == "v":
            return self.row("bvar", scope.index(t[1]))
        if k == "c":
            return self.row("const", dict(name=self.name(t[1]), us=[]))
        if k == "sort":
            return self.row("sort", t[1])
        if k == "app":
            return self.row("app", dict(fn=self.term(t[1], scope), arg=self.term(t[2], scope)))
        if k in ("lam", "forallE"):
            return self.row(k, dict(name=0, binderInfo="default", type=self.term(t[2], scope),
                                    body=self.term(t[3], (t[1],) + scope)))
        if k == "letE":
            return self.row(k, dict(name=0, type=self.term(t[2], scope), value=self.term(t[3], scope),
                                    body=self.term(t[4], (t[1],) + scope), nondep=False))
        assert k == "proj"
        return self.row(k, dict(typeName=self.name(t[3]), idx=t[1], struct=self.term(t[2], scope)))

    def axiom(self, name, ty):
        ty = self.term(ty)
        self.rows.append({"axiom": dict(name=self.name(name), type=ty, levelParams=[], isUnsafe=False)})

    def define(self, name, ty, value):
        ty, value, n = self.term(ty), self.term(value), self.name(name)
        self.rows.append({"def": dict(name=n, type=ty, value=value, all=[n], hints="abbrev",
                                      levelParams=[], safety="safe")})

    def structure(self, name, field):
        """A structure of two fields of the same type."""
        S, make = c(name), c(name + ".mk")
        n, mk, rec = self.name(name), self.name(name + ".mk"), self.name(name + ".rec")
        if "u" not in self.names:
            self.rows.append({"il": 2, "param": self.name("u")})
        u = self.name("u")
        ty = self.term(TYPE)
        ctor = self.term(pi("x", field, pi("y", field, S)))
        motive = pi("s", S, ("sort", 2))
        minor = pi("x", field, pi("y", field, app(v("M"), app(make, v("x"), v("y")))))
        rec_ty = self.term(pi("M", motive, pi("m", minor, pi("s", S, app(v("M"), v("s"))))))
        rhs = self.term(lam("M", motive, lam("m", minor,
                                             lam("x", field, lam("y", field, app(v("m"), v("x"), v("y")))))))
        self.rows.append({"inductive": {
            "types": [dict(all=[n], ctors=[mk], hasEta=True, hasLargeElim=True, hasProjections=True,
                           isImpredicative=False, isK=False, isRec=False, isUnsafe=False, levelParams=[],
                           name=n, numIndices=0, numNested=0, numParams=0, type=ty)],
            "ctors": [dict(cidx=0, induct=n, isUnsafe=False, levelParams=[], name=mk, numFields=2,
                           numParams=0, type=ctor)],
            "recs": [dict(all=[n], isUnsafe=False, k=False, levelParams=[u], name=rec, numIndices=0,
                          numMinors=1, numMotives=1, numParams=0,
                          rules=[dict(ctor=mk, nfields=2, rhs=rhs)], type=rec_ty)]}})

    def text(self):
        return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.rows)


A, B, a, a2, b = c("A"), c("B"), c("a"), c("a2"), c("b")
WIDTHS = (1, 3, 5, 6, 8, 12, 13, 14, 20, 30, 70)


def P(x):
    return app(c("P"), x)


def p(x):
    return app(c("p"), x)


def k(x):
    return app(c("k"), x)


def arrows(n, result):
    for _ in range(n):
        result = pi("_", A, result)
    return result


def const_fn(value, dom=A):
    return lam("y", dom, value)


def cases(good):
    """(name, type, value). X must be of type A, and T a type."""
    X = a2 if good else b
    T = A if good else a
    skip = app(const_fn(a), X)
    dom = app(const_fn(A), X)
    f_ty = pi("_", A, A)
    out = [
        ("unused argument", P(a), p(skip)),
        ("unused argument, inside", P(k(a)), p(k(skip))),
        ("unused argument, twice inside", P(k(k(a))), p(k(k(skip)))),
        ("unused argument, second", P(a), p(app(lam("x", A, const_fn(v("x"))), a, X))),
        ("type of an unused variable", P(a), p(app(const_fn(a, T), a2))),
        ("let function", P(a), let("f", f_ty, const_fn(a), p(app(v("f"), X)))),
        ("let function, inside", P(k(a)), let("f", f_ty, const_fn(a), p(k(app(v("f"), X))))),
        ("let function, let outside", P(k(a)),
         let("f", f_ty, const_fn(a), let("z", A, a2, p(k(app(v("f"), X)))))),
        ("unused let", P(a), p(let("x", A, X, a))),
        ("unused let, inside", P(k(a)), p(k(let("x", A, X, a)))),
        ("type of a let", P(a), p(let("x", T, a2, a))),
        ("type of a used let", P(a), p(let("x", T, a, v("x")))),
        ("field of a constructor", P(a), p(proj(0, app(c("S.mk"), a, X)))),
        ("second field of a constructor", P(a), p(proj(1, app(c("S.mk"), X, a)))),
        ("field, inside", P(k(a)), p(k(proj(0, app(c("S.mk"), a, X))))),
        ("field of a let function", P(a),
         let("s", pi("_", A, c("S")), lam("x", A, app(c("S.mk"), a, v("x"))), p(proj(0, app(v("s"), X))))),
        ("domain", pi("x", A, A), lam("x", dom, v("x"))),
        ("domain, second", pi("x", A, pi("y", A, A)), lam("x", A, lam("y", dom, v("x")))),
        ("domain by a let function", pi("x", A, A),
         let("f", pi("_", A, TYPE), const_fn(A), lam("x", app(v("f"), X), v("x")))),
        ("domain with a let", pi("x", A, A), lam("x", let("y", A, X, A), v("x"))),
        ("domain of an argument", A, app(c("use"), lam("x", dom, v("x")))),
        ("function made by a function", P(a), p(app(app(lam("y", A, const_fn(a)), X), a2))),
        ("argument of a function's result", P(a), p(app(app(lam("y", A, const_fn(a)), a2), X))),
        ("argument dropped through a wrapper", P(a),
         let("g", arrows(2, A), lam("i", A, lam("h", A, v("i"))),
             let("f", arrows(2, A), lam("i", A, lam("h", A, app(v("g"), v("i"), app(const_fn(v("h")), X)))),
                 p(app(v("f"), a, a2))))),
        ("domain of a function put to two arguments", P(a), p(app(lam("x", dom, lam("y", A, v("x"))), a, a2))),
        ("domain of a function put to two arguments, open", pi("z", A, P(v("z"))),
         lam("z", A, app(lam("x", app(const_fn(P(v("z"))), X), lam("y", A, v("x"))), p(v("z")), a2))),
        ("domain of a function type", TYPE, pi("x", dom, P(v("x")))),
        ("domain of a function type, second", TYPE, pi("x", A, pi("y", dom, P(v("y"))))),
        ("domain of a function type, open", pi("z", A, TYPE),
         lam("z", A, pi("h", app(const_fn(P(v("z"))), X), app(c("Q"), v("z"), v("h"))))),
        ("type of a let by a function", P(a), let("x", dom, a, p(v("x")))),
        ("type of a let by a function, open", pi("z", A, P(v("z"))),
         lam("z", A, let("x", app(const_fn(P(v("z"))), X), p(v("z")), v("x")))),
        ("domain that has to be unfolded", pi("x", A, A), lam("x", app(const_fn(c("Same")), X), v("x"))),
        ("domain that has to be unfolded, open", pi("z", A, pi("x", P(v("z")), P(v("z")))),
         lam("z", A, lam("x", app(const_fn(app(c("SameP"), v("z"))), X), v("x")))),
        # Nothing is left out here, but the value of the whole says what the
        # values of its parts are: those of the right application.
        ("argument that no type needs", A, app(c("q"), k(k(X)))),
        ("arguments that no type needs", A, app(c("q"), app(c("k2"), k(a), k(X)))),
        ("arguments that no type needs, first", A, app(c("q"), app(c("k2"), k(X), k(a)))),
        ("function that is a field", A, app(c("q"), k(app(proj(0, app(c("mkF"), X), "F"), a)))),
        ("function that is a field, open", pi("z", A, A),
         lam("z", A, app(c("q"), k(app(proj(0, app(c("mkF"), X), "F"), v("z")))))),
        ("function that is applied in part", A, let("f", f_ty, app(c("k2"), a), app(c("q"), app(v("f"), X)))),
        ("function that is applied in part, two arguments", A,
         let("f", arrows(2, A), app(c("k3"), a), app(c("q"), app(v("f"), a2, X)))),
        ("function that is applied in part, first of two", A,
         let("f", arrows(2, A), app(c("k3"), a), app(c("q"), app(v("f"), X, a2)))),
        ("function among the arguments", A, app(c("q"), app(c("use"), lam("x", A, app(c("k2"), v("x"), X))))),
        ("function among the arguments, its domain", A, app(c("q"), app(c("use"), lam("x", dom, k(v("x")))))),
        ("argument left out next to one that no type needs", A, app(c("q"), app(c("k2"), k(a), k(skip)))),
    ]
    # Terms that read n variables: the caches of values by what a term reads
    # have entries of several sizes.
    for n in WIDTHS:
        xs = ["x%d" % i for i in range(n)]
        call = app(c(("good%d" if good else "bad%d") % n), *map(v, xs))
        for what, ty, arg in (("", P(a), app(const_fn(a), call)),
                              (", inside", P(k(a)), k(app(const_fn(a), call)))):
            value = p(arg)
            for x in reversed(xs):
                value = lam(x, A, value)
            out.append(("%d variables%s" % (n, what), arrows(n, ty), value))
    return out


def export(name, ty, value):
    e = Export()
    e.axiom("A", TYPE)
    e.axiom("B", TYPE)
    e.axiom("a", A)
    e.axiom("a2", A)
    e.axiom("b", B)
    e.axiom("P", pi("x", A, TYPE))
    e.axiom("p", pi("x", A, P(v("x"))))
    e.axiom("k", pi("x", A, A))
    e.axiom("use", pi("f", pi("x", A, A), A))
    e.structure("S", A)
    e.structure("F", pi("x", A, A))
    e.axiom("mkF", pi("x", A, c("F")))
    e.axiom("k2", arrows(2, A))
    e.axiom("k3", arrows(3, A))
    e.axiom("q", pi("x", A, app(const_fn(A), v("x"))))   # its argument is needed, though the type is A
    e.axiom("Q", pi("x", A, pi("h", P(v("x")), TYPE)))
    e.define("Same", TYPE, A)
    e.define("SameP", pi("x", A, TYPE), lam("x", A, P(v("x"))))
    for n in WIDTHS:
        if name.startswith("%d variables" % n):
            e.axiom("good%d" % n, arrows(n, A))
            e.axiom("bad%d" % n, arrows(n, B))
    # The values that the cases come down to are known, and known to be right.
    e.define("warm1", P(a), p(a))
    e.define("warm2", P(k(a)), p(k(a)))
    e.define("warm3", P(k(k(a))), p(k(k(a))))
    e.define("warm4", pi("x", A, A), lam("x", A, v("x")))
    e.define("warm5", A, app(c("use"), lam("x", A, v("x"))))
    e.define("warm6", pi("z", A, P(v("z"))), lam("z", A, p(v("z"))))
    e.define("warm7", pi("z", A, TYPE), lam("z", A, app(c("SameP"), v("z"))))
    e.define("warm8", A, app(c("q"), app(c("k2"), k(a), k(a))))
    # P z and SameP z, at a variable: known to be types where a binder has them.
    for warm, dom in ("warm9", P(v("z"))), ("warm10", app(c("SameP"), v("z"))):
        e.define(warm, pi("z", A, TYPE), lam("z", A, pi("h", dom, app(c("Q"), v("z"), v("h")))))
    e.define("test", ty, value)
    return e.text()


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else "./pluplu"
    oracle = sys.argv[2] if len(sys.argv) > 2 else None
    env = {key: val for key, val in os.environ.items() if not key.startswith("PLU_")}
    runs = [("alone", {}), ("both kernels", {"PLU_BOTH": "1", "PLU_FAST": "1"}),
            ("reference kernel", {"PLU_FAST": "0"})]
    wrong = count = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for good in (True, False):
            for name, ty, value in cases(good):
                path.write_text(export(name, ty, value))
                want = 0 if good else 1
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
                count += 1
                off = ["%s: %s" % (how, code) for how, code in got.items() if code != want]
                if off:
                    wrong += 1
                    print("WRONG  %s, %s, expected %d: %s" % (name, "good" if good else "bad", want, ", ".join(off)))
    print("%d cases, %d wrong" % (count, wrong))
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
