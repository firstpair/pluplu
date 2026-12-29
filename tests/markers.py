#!/usr/bin/env python3
"""outParam, semiOutParam, optParam and autoParam, with Lean's meaning and with others.

Run with python3 tests/markers.py ./pluplu [LEANCHECKER_4.38 [LEANCHECKER_4.37]].

Each of the four is defined to be its first argument. They tell something to
Lean's elaborator, and the recursor of an inductive type is made without them:
Lean's kernel takes whatever has such a name off the types of the parameters,
indices and fields, and off the last argument. It asks for the name alone. But a
file may declare anything by that name, even the very type that the recursor is
for:

    inductive outParam (A : Type) : Type
    theorem bad : False := outParam.rec Prop (fun _ => False) False

The recursor as Lean makes it takes any element of A for one of the type, which
has none. So Lean's own checkers accept these proofs of False (4.37.1 and
4.38.0-rc1 do). We may take off a mark only where that changes nothing.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import Export, app, c, lam, pi, v


PROP, TYPE, SORT = ("sort", 0), ("sort", 1), ("sort", 2)    # the last is Sort u
F, T, TT = c("False"), c("True"), c("True.intro")
ONE, TWO = ("outParam", "semiOutParam"), ("optParam", "autoParam")   # by their arguments
RIGHT, WRONG, EITHER = 0, 1, None


class File(Export):
    """Inductive types whose recursors the file states or leaves to the checker."""
    def __init__(self, version):
        super().__init__()
        self.version = version
        self.rows[0]["meta"]["format"]["version"] = version
        self.rows.append({"il": 2, "param": self.name("u")})
        M, seen = v("M"), pi("t", T, SORT)
        self.block("False", PROP, [], stated=(pi("M", pi("t", F, SORT), pi("t", F, app(M, v("t")))), []))
        self.block("True", PROP, [("True.intro", T)], k=True,
                   stated=(pi("M", seen, pi("m", app(M, TT), pi("t", T, app(M, v("t"))))),
                           [("True.intro", 0, lam("M", seen, lam("m", app(M, TT), v("m"))))]))

    def term(self, t, scope=()):
        if t[0] == "cl":
            return self.row("const", dict(name=self.name(t[1]), us=list(t[2])))
        return super().term(t, scope)

    def define(self, name, ty, value, lps=(), kind="def"):
        ty, value, n = self.term(ty), self.term(value), self.name(name)
        d = dict(name=n, type=ty, value=value, all=[n], levelParams=[self.name(x) for x in lps])
        if kind == "def":
            d.update(hints="abbrev", safety="safe")
        self.rows.append({kind: d})

    def block(self, name, ty, ctors, params=0, indices=0, large=True, k=False, one=False, rec=False, stated=None):
        """stated: the type of the recursor and its rules."""
        def fields(t):
            n = 0
            while t[0] == "forallE":
                t, n = t[3], n + 1
            return n - params
        n = self.name(name)
        base = dict(isUnsafe=False, numParams=params)
        if self.version < "3.2":
            more = dict(isReflexive=rec == "function")
        else:
            more = dict(hasEta=one and not rec, hasLargeElim=large, hasProjections=one, isImpredicative=False, isK=k)
        types = [dict(base, all=[n], ctors=[self.name(x) for x, _ in ctors], isRec=bool(rec), levelParams=[], name=n,
                      numIndices=indices, numNested=0, type=self.term(ty), **more)]
        made = [dict(base, cidx=i, induct=n, levelParams=[], name=self.name(x), numFields=fields(t), type=self.term(t))
                for i, (x, t) in enumerate(ctors)]
        recs = []
        if stated:
            ty, rules = stated
            recs = [dict(base, all=[n], k=k, levelParams=[self.name("u")] if large else [], name=self.name(name + ".rec"),
                         numIndices=indices, numMinors=len(ctors), numMotives=1, type=self.term(ty),
                         rules=[dict(ctor=self.name(x), nfields=nf, rhs=self.term(rhs)) for x, nf, rhs in rules])]
        self.rows.append({"inductive": {"types": types, "ctors": made, "recs": recs}})

    def prove_false(self, proof):
        self.define("bad", F, proof, kind="thm")


def of_itself(f, name, how):
    """The name is that of the type that is declared, which has no element."""
    binders = [("A", TYPE)] if name in ONE else [("A", TYPE), ("B", v("A"))]
    if how == "of one argument more":
        binders.append(("C", TYPE))
    ty, itself = TYPE, app(c(name), *(v(x) for x, _ in binders))
    for x, t in reversed(binders):
        ty = pi(x, t, ty)
    major = v("A") if how == "taken off" else itself
    rec = pi("M", pi("t", major, SORT), pi("t", major, app(v("M"), v("t"))))
    for x, t in reversed(binders):
        rec = pi(x, t, rec)
    f.block(name, ty, [], params=len(binders), stated=None if how == "not stated" else (rec, []))
    if how in ("taken off", "not stated"):
        args = [PROP, F][:len(binders)]
        f.prove_false(app(("cl", name + ".rec", [0]), *args, lam("t", PROP, F), F))
        # If the file leaves the recursor to Lean, it depends on the names which of
        # the two Lean comes to first, and if the proof finds a recursor.
        return WRONG, RIGHT if how == "taken off" else EITHER
    # Lean wants the recursor as it makes it, which is this one if the number of
    # arguments is another.
    return RIGHT, RIGHT if how == "of one argument more" else WRONG


def declare(f, name, meaning):
    """Give the name a meaning, and return how to put it to a type."""
    rest = (lambda t: t) if name in ONE else (lambda t: pi("x", T, t))
    if meaning == "a type":
        # with one constructor, which takes an element of the argument
        binders = [("A", PROP)] if name in ONE else [("A", PROP), ("x", T)]
        args = [v(x) for x, _ in binders]
        itself, M = app(c(name), *args), v("M")
        make = pi("y", v("A"), itself)
        motive, minor = pi("t", itself, SORT), pi("y", v("A"), app(M, app(c(name + ".mk"), *args, v("y"))))
        rec = pi("M", motive, pi("m", minor, pi("t", itself, app(M, v("t")))))
        rule = lam("M", motive, lam("m", minor, lam("y", v("A"), app(v("m"), v("y")))))
        for x, t in reversed(binders):
            make, rec, rule = pi(x, t, make), pi(x, t, rec), lam(x, t, rule)
        f.block(name, pi("A", PROP, rest(TYPE)), [(name + ".mk", make)], params=len(args), one=True,
                stated=(rec, [(name + ".mk", 1, rule)]))
        return lambda t: app(c(name), t) if name in ONE else app(c(name), t, TT)
    body = {"Lean's": v("A"), "Lean's in two steps": app(c("same"), v("A")), "another": pi("x", v("A"), v("A")), "always True": T}[meaning]
    if meaning == "Lean's in two steps":
        f.define("same", pi("A", PROP, PROP), lam("A", PROP, v("A")))
    f.define(name, pi("A", PROP, rest(PROP)), lam("A", PROP, body if name in ONE else lam("x", T, body)))
    return lambda t: app(c(name), t) if name in ONE else app(c(name), t, TT)


def make_type(f, marked, seen, place):
    """A type W with a parameter, index, field or argument of a field of the type `marked`, which is `seen` in the recursor."""
    W, M, m = c("W"), v("M"), v("m")
    if place == "field":
        ctor = pi("a", marked, W)
        motive, minor = pi("w", W, SORT), pi("a", seen, app(M, app(c("W.mk"), v("a"))))
        rec = pi("M", motive, pi("m", minor, pi("t", W, app(M, v("t")))))
        rule = lam("M", motive, lam("m", minor, lam("a", seen, app(m, v("a")))))
        f.block("W", TYPE, [("W.mk", ctor)], one=True, stated=(rec, [("W.mk", 1, rule)]))
    elif place == "parameter":
        Wa = app(W, v("a"))
        motive, minor = pi("w", Wa, SORT), app(M, app(c("W.mk"), v("a")))
        rec = pi("a", seen, pi("M", motive, pi("m", minor, pi("t", Wa, app(M, v("t"))))))
        rule = lam("a", seen, lam("M", motive, lam("m", minor, m)))
        f.block("W", pi("a", marked, TYPE), [("W.mk", pi("a", marked, Wa))], params=1, one=True, stated=(rec, [("W.mk", 0, rule)]))
    elif place == "index":
        Wa = app(W, v("a"))
        motive = pi("a", seen, pi("w", Wa, SORT))
        minor = pi("a", seen, app(M, v("a"), app(c("W.mk"), v("a"))))
        rec = pi("M", motive, pi("m", minor, pi("a", seen, pi("t", Wa, app(M, v("a"), v("t"))))))
        rule = lam("M", motive, lam("m", minor, lam("a", seen, app(m, v("a")))))
        f.block("W", pi("a", marked, TYPE), [("W.mk", pi("a", marked, Wa))], indices=1, stated=(rec, [("W.mk", 1, rule)]))
    else:
        # W.mk (g : marked -> W). The type of g stays as it is, the hypothesis for g is about any a.
        g = pi("a", marked, W)
        motive, m1 = pi("w", W, SORT), app(M, c("W.z"))
        hyp = pi("a", seen, app(M, app(v("g"), v("a"))))
        m2 = pi("g", g, pi("h", hyp, app(M, app(c("W.mk"), v("g")))))
        rec = pi("M", motive, pi("n", m1, pi("m", m2, pi("t", W, app(M, v("t"))))))
        again = app(("cl", "W.rec", [2]), M, v("n"), m, app(v("g"), v("a")))
        over = lambda t: lam("M", motive, lam("n", m1, lam("m", m2, t)))
        f.block("W", TYPE, [("W.z", W), ("W.mk", pi("g", g, W))], rec="function",
                stated=(rec, [("W.z", 0, over(v("n"))),
                              ("W.mk", 1, over(lam("g", g, app(m, v("g"), lam("a", seen, again)))))]))


def in_another(f, name, meaning, place, off):
    """The type `name True`. off: as the recursor states it, the mark is taken off."""
    marked = declare(f, name, meaning)(T)
    make_type(f, marked, T if off else marked, place)
    if meaning.startswith("Lean's"):
        # Lean compares term by term: what is equal by definition only will not do.
        return (RIGHT, RIGHT) if off else (WRONG, WRONG)
    return (WRONG, WRONG) if off else (RIGHT, WRONG)


# How many of two marks we take off: both, if that changes nothing, although
# without the outer one alone it may be another type; or else the outer one, if
# that changes nothing, or none. Lean always takes off both, and then checks the
# types in the recursor. So it refuses every file where that changes something.
BOTH = {("Lean's", "Lean's"): 2, ("always True", "another"): 2, ("Lean's", "another"): 1, ("another", "Lean's"): 0}


def two_marks(f, outer, inner, meanings, place, off):
    """The type `outer (inner True)`. off: how many marks are taken off in the recursor."""
    put, one = declare(f, outer, meanings[0]), declare(f, inner, meanings[1])(T)
    make_type(f, put(one), (put(one), one, T)[off], place)
    return RIGHT if off == BOTH[meanings] else WRONG, RIGHT if off == BOTH[meanings] == 2 else WRONG


def cases():
    for name in ONE + TWO:
        for how in ("taken off", "not stated", "left on", "of one argument more"):
            yield (name, "the type itself", how), of_itself, (name, how)
        for meaning in ("Lean's", "Lean's in two steps", "another", "a type"):
            for place in ("field", "parameter", "index", "function"):
                for off in (True, False):
                    yield (name, "means " + meaning, place, "taken off" if off else "left on"), in_another, (name, meaning, place, off)
    for outer, inner in (ONE, TWO[::-1], (ONE[1], TWO[0]), (TWO[1], ONE[0])):
        for meanings in BOTH:
            for place in ("field", "index"):
                for off in range(3):
                    yield (outer + " of " + inner, " and ".join(meanings), place, "%d off" % off), two_marks, (outer, inner, meanings, place, off)


def main():
    if len(sys.argv) not in (2, 3, 4):
        raise SystemExit(__doc__)
    oracles = {"3.2.0": sys.argv[2:3], "3.1.0": sys.argv[3:4]}
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    env["ASAN_OPTIONS"] = "detect_leaks=0"
    failed = files = false = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "markers.ndjson"
        for version in ("3.2.0", "3.1.0"):
            for label, make, args in cases():
                f = File(version)
                want, lean = make(f, *args)
                path.write_text(f.text())
                files += 1
                false += lean == RIGHT and want == WRONG
                runs = [([sys.argv[1], "-j", "1", str(path)], more, want) for more in ({}, {"PLU_BOTH": "1"}, {"PLU_FAST": "0"})]
                runs += [([o, "--silent", "--from-export", str(path)], {}, lean) for o in oracles[version] if lean is not EITHER]
                for cmd, more, code in runs:
                    p = subprocess.run(cmd, capture_output=True, text=True, stdin=subprocess.DEVNULL, env={**env, **more})
                    if p.returncode != code:
                        failed += 1
                        said = (p.stderr + p.stdout).strip().splitlines()
                        print("WRONG", version, ", ".join(label), os.path.basename(cmd[0]), more or "",
                              f"exit {p.returncode}, not {code}: {' '.join(said)[:240]}", flush=True)
    print(f"{files} files, {false} of them proofs of False that Lean accepts: {failed} runs wrong")
    return failed != 0


if __name__ == "__main__":
    sys.exit(main())
