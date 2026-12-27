#!/usr/bin/env python3
"""A structure's element against a constructor's application, field by field.

s = mk s.0 h s.2 holds whatever the proof h is, so the fast kernel does not
compare fields that are proofs. It must still find every other difference, also
in fields that come after a proof or depend on one, and in fields that are
proofs for some parameters or universes only.

Every case is written in format 3.2 and again in format 3.1.

Run with python3 tests/eta.py ./pluplu [leanchecker of Lean 4.38 [of 4.37]].
The optional oracles must support --from-export.
"""
import os
import re
import subprocess
import sys
import tempfile

from blocks import A, PROP, TYPE, File, a
from left_out import app, c, lam, pi, v


def prj(S, i, t=v("s")):
    return ("projof", S, i, t)


def export(blocks, X, other, version):
    """Q X s -> Q X other, by the identity: right if s : X and `other` are equal."""
    f = File(version)
    P, H = c("P"), c("H")
    f.axiom("P", pi("x", A, PROP))
    f.axiom("ax", pi("x", A, app(P, v("x"))))
    f.axiom("a2", A)
    f.axiom("p2", H)
    # families over a proof: of propositions, and of types with two elements at least
    f.axiom("R", pi("h", H, PROP))
    f.axiom("r", pi("h", H, app(c("R"), v("h"))))
    f.axiom("F", pi("x", A, pi("h", app(P, v("x")), TYPE)))
    f.axiom("f1", pi("x", A, pi("h", app(P, v("x")), app(c("F"), v("x"), v("h")))))
    for x in blocks:
        f.block(**x)
    ty = pi("s", X, pi("q", app(c("Q"), X, v("s")), app(c("Q"), X, other)))
    f.define("t", ty, lam("s", X, lam("q", app(c("Q"), X, v("s")), v("q"))))
    return f.text()


def cases():
    """name, the blocks, the type of s, what it is compared with"""
    P, H, F, R = c("P"), c("H"), c("F"), c("R")

    def one(name, *fields, X=None):
        ty = c(name)
        for x, t in reversed(fields):
            ty = pi(x, t, ty)
        return [dict(types=[(name, TYPE, [(name + ".mk", ty)])])]

    S, mk = c("S"), c("S.mk")
    s = one("S", ("x", A), ("h", app(P, v("x"))))
    yield "good: the proof itself", s, S, app(mk, prj("S", 0), prj("S", 1))
    yield "good: another proof", s, S, app(mk, prj("S", 0), app(c("ax"), prj("S", 0)))
    yield "another element", s, S, app(mk, a, app(c("ax"), a))
    yield "a proof of something else", s, S, app(mk, prj("S", 0), app(c("ax"), a))
    yield "a proof of something else twice", s, S, app(mk, a, prj("S", 1))

    s = one("S", ("x", A), ("h", app(P, v("x"))), ("y", app(F, v("x"), v("h"))))
    p0 = app(c("ax"), prj("S", 0))
    yield "good: what comes after another proof", s, S, app(mk, prj("S", 0), p0, prj("S", 2))
    yield "a difference after another proof", s, S, app(mk, prj("S", 0), p0, app(c("f1"), prj("S", 0), p0))
    yield "a difference after the same proof", s, S, app(mk, prj("S", 0), prj("S", 1), app(c("f1"), prj("S", 0), prj("S", 1)))

    s = one("S", ("h", H), ("k", app(R, v("h"))), ("x", A))
    yield "good: a proof about a proof", s, S, app(mk, c("p2"), app(c("r"), c("p2")), prj("S", 2))
    yield "good: the first proof only", s, S, app(mk, c("p2"), prj("S", 1), prj("S", 2))
    yield "a difference after two proofs", s, S, app(mk, c("p"), app(c("r"), c("p")), c("a2"))

    s = one("S", ("x", A), ("h", app(c("KP"), app(P, v("x")), A, a)))
    yield "good: a proposition that unfolds", s, S, app(mk, prj("S", 0), app(c("ax"), prj("S", 0)))
    yield "another element, a proposition that unfolds", s, S, app(mk, a, app(c("ax"), a))
    s = one("S", ("x", app(c("K1"), A, TYPE, A)), ("y", app(c("K"), A, A, a)))
    yield "a type that unfolds", s, S, app(mk, prj("S", 0), a)
    yield "good: a type that unfolds", s, S, app(mk, prj("S", 0), prj("S", 1))

    # a parameter that is a proposition, and one that is a type
    pX = pi("X", PROP, pi("h", v("X"), pi("x", A, app(c("G"), v("X")))))
    s = [dict(types=[("G", pi("X", PROP, TYPE), [("G.mk", pX)])], params=1)]
    G = app(c("G"), H)
    yield "good: proof of a parameter", s, G, app(c("G.mk"), H, c("p2"), prj("G", 1))
    yield "a difference after a proof of a parameter", s, G, app(c("G.mk"), H, c("p2"), a)
    pX = pi("X", TYPE, pi("h", v("X"), pi("x", A, app(c("G"), v("X")))))
    s = [dict(types=[("G", pi("X", TYPE, TYPE), [("G.mk", pX)])], params=1)]
    G = app(c("G"), A)
    yield "good: element of a parameter", s, G, app(c("G.mk"), A, prj("G", 0), prj("G", 1))
    yield "another element of a parameter", s, G, app(c("G.mk"), A, a, prj("G", 1))


class Universes(File):
    """W.{u} (X : Sort u) with a field of type X, which is a proof if u is 0."""

    def __init__(self, version):
        super().__init__(version)
        u = self.name("u")
        self.rows.append({"il": 3, "param": u})
        self.rows.append({"il": 4, "max": [1, 3]})
        W = ("cl", "W", [3])
        self.block([("W", pi("X", ("sort", 3), ("sort", 4)), [("W.mk", pi("X", ("sort", 3), pi("x", v("X"), app(W, v("X")))))])],
                   params=1, lps=["u"])


def universe_cases(version):
    for name, level, X, other in (("good: a proof in this universe", 0, c("H"), c("p2")), ("no proof in this universe", 1, A, a),
                                  ("good: the same in this universe", 1, A, prj("W", 0))):
        f = Universes(version)
        f.axiom("p2", c("H"))
        W = app(("cl", "W", [level]), X)
        q = pi("q", app(c("Q"), W, v("s")), app(c("Q"), W, app(("cl", "W.mk", [level]), X, other)))
        f.define("t", pi("s", W, q), lam("s", W, lam("q", app(c("Q"), W, v("s")), v("q"))))
        yield name, f.text()


def main():
    binary = os.path.abspath(sys.argv[1])
    oracles = [os.path.abspath(x) for x in sys.argv[2:] if x != "-v"]
    n = wrong = accepted = 0
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "case.ndjson")
        for k, version in enumerate(("3.2.0", "3.1.0")):
            texts = [(name, export(blocks, X, other, version)) for name, blocks, X, other in cases()]
            for name, text in texts + list(universe_cases(version)):
                with open(path, "w") as f:
                    f.write(text)
                got, gave_up = {}, None
                for what, env in (("reference kernel", {"PLU_FAST": "0"}), ("pluplu", {}), ("both", {"PLU_BOTH": "1"}),
                                  ("general reader", {"PLU_READER": "general"})):
                    r = subprocess.run([binary, "-j", "1", path], env={**os.environ, **env}, stdin=subprocess.DEVNULL,
                                       capture_output=True, text=True)
                    got[what] = r.returncode
                    if what == "both":
                        m = re.search(r"(\d+) given up by the fast kernel", r.stderr)
                        gave_up = int(m[1]) if m else None
                if k < len(oracles):
                    r = subprocess.run([oracles[k], "--silent", "--from-export", path], stdin=subprocess.DEVNULL,
                                       capture_output=True)
                    got["Lean"] = 0 if r.returncode == 0 else 1
                n += 1
                want = 0 if name.startswith("good") else 1
                # The fast kernel is to see what is good by itself.
                good = set(got.values()) == {want} and gave_up == 0
                accepted += got["pluplu"] == 0
                wrong += not good
                if not good or "-v" in sys.argv[2:]:
                    print("%s %-45s given up %s  %s" % (version, name, gave_up, " ".join("%s=%d" % x for x in got.items())))
    print("%d cases, %d accepted, %d wrong" % (n, accepted, wrong))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
