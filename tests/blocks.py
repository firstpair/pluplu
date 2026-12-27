#!/usr/bin/env python3
"""What a constructor may know of its own block.

The fast kernel types what the file states for an inductive block. While Lean
checks a constructor, the types of the block are there as mere constants: no
constructor, no recursor, no projection, no eta. Each case puts a term into the
type of a field where only typing can find fault with it, since the field's type
unfolds to one that does not mention it. "after": the same term in a definition
after the block, where all of it is known, is fine. "backwards": that definition
is checked first, and the block must see nothing of what was learnt from it.

Every case is written in format 3.2 and again in format 3.1, whose rules are
those of Lean 4.37.

Run with python3 tests/blocks.py ./pluplu [leanchecker of Lean 4.38 [of 4.37]].
The optional oracles must support --from-export.
"""
import os
import subprocess
import sys
import tempfile

from left_out import Export, app, c, lam, let, pi, proj, v

PROP, TYPE, TYPE1 = ("sort", 0), ("sort", 1), ("sort", 2)
A, B, a, b, p = c("A"), c("B"), c("a"), c("b"), c("p")


class File(Export):
    def __init__(self, version="3.2.0"):
        super().__init__()
        self.version = version
        self.rows[0]["meta"]["format"]["version"] = version
        self.rows.append({"il": 2, "succ": 1})
        self.level = {}
        self.axiom("A", TYPE)
        self.axiom("B", TYPE)
        self.axiom("a", A)
        self.axiom("b", B)
        self.axiom("H", PROP)
        self.axiom("p", c("H"))
        self.axiom("Q", pi("X", TYPE, pi("x", v("X"), TYPE)))
        # K X Y y is X, KP the same for a proposition, K1 for a type Y : Type 1
        for name, sx, sy in (("K", TYPE, TYPE), ("KP", PROP, TYPE), ("K1", TYPE, TYPE1)):
            self.define(name, pi("X", sx, pi("Y", sy, pi("y", v("Y"), sx))),
                        lam("X", sx, lam("Y", sy, lam("y", v("Y"), v("X")))))
        # a family with a parameter, to nest in
        self.block([("L", pi("X", TYPE, TYPE),
                     [("L.nil", pi("X", TYPE, app(c("L"), v("X")))),
                      ("L.one", pi("X", TYPE, pi("x", v("X"), app(c("L"), v("X")))))])], params=1)

    def term(self, t, scope=()):
        if t[0] == "cl":     # a constant at levels
            return self.row("const", dict(name=self.name(t[1]), us=list(t[2])))
        if t[0] == "projof":
            return self.row("proj", dict(typeName=self.name(t[1]), idx=t[2], struct=self.term(t[3], scope)))
        return super().term(t, scope)

    def block(self, types, params=0, nested=0, rec=False, large=True, lps=(), projections=None):
        """types: (name, type, [(constructor, type)]). No recursor is stated."""
        ts, cs = [], []
        names = [self.name(n) for n, _, _ in types]
        lps = [self.name(x) for x in lps]
        for n, ty, ctors in types:
            idx = 0
            fields = [self.count(t) - params for _, t in ctors]
            one = len(ctors) == 1 and self.count(ty) == params
            if self.version < "3.2":
                more = dict(isReflexive=False)
            else:
                more = dict(hasEta=one and not rec, hasLargeElim=large, hasProjections=one if projections is None else projections,
                            isImpredicative=False, isK=False)
            ts.append(dict(all=names, ctors=[self.name(x) for x, _ in ctors], isRec=rec, isUnsafe=False, levelParams=lps,
                           name=self.name(n), numIndices=self.count(ty) - params, numNested=nested, numParams=params,
                           type=self.term(ty), **more))
            for (x, t), k in zip(ctors, fields):
                cs.append(dict(cidx=idx, induct=self.name(n), isUnsafe=False, levelParams=lps, name=self.name(x),
                               numFields=k, numParams=params, type=self.term(t)))
                idx += 1
        self.rows.append({"inductive": {"types": ts, "ctors": cs, "recs": []}})

    @staticmethod
    def count(t):
        n = 0
        while t[0] == "forallE":
            t, n = t[3], n + 1
        return n


def field(Y, y):
    """A type that unfolds to A and mentions y : Y."""
    return app(c("K"), A, Y, y)


def ok(y=a):
    return field(A, y)


# name -> (blocks, term : type that is fine after them or None)
def cases():
    N, S, T, U = c("N"), c("S"), c("T"), c("U")

    def n_block(term, ty=A, more=()):
        return [dict(types=[("N", TYPE, [("N.z", N), ("N.c", pi("x", N, pi("h", field(ty, term), N))), *more])], rec=True)]

    yield "good", n_block(a), None
    yield "good: its type as an argument", n_block(lam("n", N, v("n")), pi("n", N, N)), None
    yield "ill-typed argument", n_block(b), None
    yield "ill-typed function", n_block(app(lam("y", B, a), a)), None
    yield "a constructor before it", n_block(c("N.z"), N), (c("N.z"), N)
    yield "itself", n_block(c("N.c"), pi("x", N, pi("h", A, N))), (c("N.c"), pi("x", N, pi("h", A, N)))
    yield "a constructor after it", n_block(c("N.d"), N, [("N.d", N)]), (c("N.d"), N)
    bare = [dict(types=[("N", TYPE, [("N.z", N), ("N.c", pi("h", ok(), N))])])]
    rec = app(("cl", "N.rec", [1]), lam("n", N, A), a, lam("h", A, a))
    yield "its recursor", [dict(types=[("N", TYPE, [("N.z", N), ("N.c", pi("h", field(pi("n", N, A), rec), N))])])], \
        (rec, pi("n", N, A))
    # The block supplies N.rec only to the declarations after it.
    yield "good: the recursor afterwards", bare, (rec, pi("n", N, A))
    yield "wrong result type for the recursor", bare, (rec, pi("n", N, B))
    # No level parameter or recursor term appears in the file before this
    # use. The two constructors reduce to different types.
    motive = lam("l", app(c("L"), A), TYPE)
    choose = app(("cl", "L.rec", [2]), A, motive, B, lam("x", A, A))
    for label, xs, right, wrong in (("nil", app(c("L.nil"), A), b, a),
                                    ("one", app(c("L.one"), A, a), a, b)):
        ty = app(choose, xs)
        yield "good: unstated recursor on " + label, [], (right, ty)
        yield "wrong branch on " + label, [], (wrong, ty)

    get = lam("s", S, ("projof", "S", 0, v("s")))
    yield "good structure", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, pi("y", ok(v("x")), S)))])])], (get, pi("s", S, A))
    # A structure whose fields mention it is recursive: it has projections, but not eta.
    def recursive(term, ty):
        return [dict(types=[("S", TYPE, [("S.mk", pi("x", A, pi("y", field(ty, term), S)))])], rec=True)]
    yield "good: recursive structure", recursive(lam("s", S, a), pi("s", S, A)), (get, pi("s", S, A))
    yield "its projection", recursive(get, pi("s", S, A)), (get, pi("s", S, A))
    yield "its projection, of a field", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, pi("s", S, pi(
        "y", field(A, ("projof", "S", 0, v("s"))), S))))])], rec=True)], (get, pi("s", S, A))
    yield "the other type's projection", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, S))]), ("T", TYPE, [
        ("T.mk", pi("s", S, pi("y", field(A, ("projof", "S", 0, v("s"))), T)))])], rec=True)], (get, pi("s", S, A))
    yield "a projection that is not there", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, S))])])], \
        (lam("s", S, ("projof", "S", 1, v("s"))), pi("s", S, A))

    # s = t for s, t : U holds only once U is known to have but one element
    def same(X):
        fn = lam("s", X, lam("t", X, lam("q", app(c("Q"), X, v("s")), app(lam("r", app(c("Q"), X, v("t")), a), v("q")))))
        return fn, pi("s", X, pi("t", X, pi("q", app(c("Q"), X, v("s")), A)))
    fn, ty = same(U)
    yield "good: one element", [dict(types=[("U", TYPE, [("U.mk", pi("h", c("H"), U))])])], (fn, ty)
    yield "it has one element", [dict(types=[("U", TYPE, [("U.mk", pi("h", app(c("KP"), c("H"), ty, fn), U))])], rec=True)], (fn, ty)
    fn, ty = same(S)
    yield "two elements, perhaps", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, S))])])], (fn, ty)
    # x = mk x.0
    s0 = app(c("S.mk"), ("projof", "S", 0, v("s")))
    fn = lam("s", S, lam("q", app(c("Q"), S, v("s")), app(lam("r", app(c("Q"), S, s0), a), v("q"))))
    ty = pi("s", S, pi("q", app(c("Q"), S, v("s")), A))
    yield "good: eta afterwards", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, S))])])], (fn, ty)
    yield "its eta", [dict(types=[("S", TYPE, [("S.mk", pi("x", A, pi("y", field(ty, fn), S)))])], rec=True)], None

    # types that name the block
    TA = pi("x", A, TYPE)      # what the type of T below unfolds to
    yield "good: a type to unfold", [dict(types=[("T", pi("x", app(c("K1"), A, TYPE, A), TYPE), [])])], (T, TA)
    yield "a type that names itself", [dict(types=[("T", pi("x", app(c("K1"), A, TA, T), TYPE), [])])], None
    yield "good: two types", [dict(types=[("T", TYPE, [("T.z", T), ("T.u", pi("x", U, T))]), ("U", TYPE, [("U.t", pi("x", T, U))])],
                                   rec=True)], None
    yield "a type that names the one before", [dict(types=[
        ("T", TYPE, [("T.z", T)]), ("U", pi("x", app(c("K1"), A, TYPE, T), TYPE), [])])], None
    yield "a constructor that names the other type's", [dict(types=[
        ("T", TYPE, [("T.z", T)]), ("U", TYPE, [("U.t", pi("x", field(T, c("T.z")), U))])])], None
    yield "good: two types, alone", [dict(types=[
        ("T", TYPE, [("T.z", T)]), ("U", TYPE, [("U.t", pi("x", ok(), U))])])], None

    # nested
    def nest(term, ty=A):
        return [dict(types=[("T", TYPE, [("T.z", T), ("T.n", pi("l", app(c("L"), T), pi("h", field(ty, term), T)))])], rec=True, nested=1)]
    yield "good: nested", nest(a), None
    yield "nested, ill-typed", nest(b), None
    yield "nested, a constructor before it", nest(c("T.z"), T), None
    yield "nested, ill-typed parameter", [dict(types=[("T", TYPE, [("T.z", T), ("T.n", pi("l", app(c("L"), app(c("K"), T, A, b)), T))])],
                                               rec=True, nested=1)], None
    yield "good: nested, parameter to unfold", [dict(types=[("T", TYPE, [("T.z", T), ("T.n", pi("l", app(c("L"), app(c("K"), T, A, a)), T))])],
                                                    rec=True, nested=1)], None

    # parameters
    F = c("F")
    yield "good: parameter", [dict(types=[("F", pi("X", TYPE, TYPE), [("F.mk", pi("X", TYPE, pi("x", v("X"), pi(
        "h", app(c("K"), A, v("X"), v("x")), app(F, v("X"))))))])], params=1)], None
    yield "parameter, ill-typed", [dict(types=[("F", pi("X", TYPE, TYPE), [("F.mk", pi("X", TYPE, pi("x", v("X"), pi(
        "h", app(c("K"), A, v("X"), a), app(F, v("X"))))))])], params=1)], None
    yield "parameter, a constructor before it", [dict(types=[("F", pi("X", TYPE, TYPE), [
        ("F.nil", pi("X", TYPE, app(F, v("X")))),
        ("F.mk", pi("X", TYPE, pi("h", field(app(F, v("X")), app(c("F.nil"), v("X"))), app(F, v("X")))))])], params=1)], None
    yield "let", [dict(types=[("N", TYPE, [("N.z", N), ("N.c", pi("h", let("y", N, c("N.z"), A), N))])])], None
    yield "good: let", [dict(types=[("N", TYPE, [("N.z", N), ("N.c", pi("h", let("y", A, a, A), N))])])], None


def export(blocks, after, warm, version):
    f = File(version)
    for x in blocks:
        f.block(**x)
    if after and warm != "no":
        term, ty = after
        f.define("after", ty, term)
    return f.text()


def main():
    binary = os.path.abspath(sys.argv[1])
    oracles = [os.path.abspath(x) for x in sys.argv[2:] if x != "-v"]
    n = wrong = accepted = 0
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "case.ndjson")
        for k, version in enumerate(("3.2.0", "3.1.0")):
            for name, blocks, after in cases():
                for warm in ("no", "after") if after else ("no",):
                    with open(path, "w") as f:
                        f.write(export(blocks, after, warm, version))
                    got = {}
                    for what, env in (("reference kernel", {"PLU_FAST": "0"}), ("pluplu", {}), ("both", {"PLU_BOTH": "1"}),
                                      ("backwards", {"PLU_LARGE": "0"}), ("general reader", {"PLU_READER": "general"})):
                        r = subprocess.run([binary, "-j", "1", path], env={**os.environ, **env}, stdin=subprocess.DEVNULL,
                                           capture_output=True)
                        got[what] = r.returncode
                    if k < len(oracles):
                        r = subprocess.run([oracles[k], "--silent", "--from-export", path], stdin=subprocess.DEVNULL,
                                           capture_output=True)
                        got["Lean"] = 0 if r.returncode == 0 else 1
                    n += 1
                    good = len(set(got.values())) == 1 and set(got.values()) <= {0, 1}
                    # Lean 4.37 does not yet take a structure of proofs for one with a single element.
                    fine = name.startswith("good") and not (k and warm == "after" and name == "good: one element")
                    if fine and got["reference kernel"] != 0:
                        good = False
                    accepted += got["reference kernel"] == 0
                    if not good:
                        wrong += 1
                    if not good or "-v" in sys.argv[2:]:
                        print("%s %-45s %-6s %s" % (version, name, warm, " ".join("%s=%d" % x for x in got.items())))
    print("%d cases, %d accepted, %d wrong" % (n, accepted, wrong))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
