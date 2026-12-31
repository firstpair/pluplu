#!/usr/bin/env python3
"""What a record says besides its terms.

Small files with one thing changed that is no part of a term: a constant is
called unsafe, a quotient constant is stated as something else, a type gives
another number of indices, a row has a key too many. The two releases judge many
of them differently. Lean 4.38 (export format 3.2) compares every record with
what its kernel made. Lean 4.37 (format 3.1) overlooks a lot, but it looks in the
end whether the four constants of the quotient came out as the file states them.

Every case is written in both formats. tests/records.txt has Lean's verdicts,
first for format 3.1 and then for 3.2:

  A  accepted             a  accepted, and pluplu may decline
  R  rejected             r  rejected, and pluplu may decline
  x  accepted, and pluplu rejects: the format does not allow it
  -  the format has no such case

Not here: with Lean 4.37 a right definition that uses `Quot.lift` without naming
`Quot` is accepted or rejected depending on its own name. pluplu accepts it.

Run with python3 tests/records.py ./pluplu [leanchecker of Lean 4.38 [of 4.37]].
The optional oracles must support --from-export; with them the list is compared
as well, and with both and --write it is written anew.
"""
import json
import os
import re
import subprocess
import sys
import tempfile

from blocks import File, A, PROP, TYPE, a
from left_out import app, c, lam, pi, v

VERSIONS = ("3.1.0", "3.2.0")
LIST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "records.txt")
QUOT = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")
N, P = c("N"), c("P")


class Records(File):
    """The level parameters u and v are levels 3 and 4."""

    def __init__(self, version):
        super().__init__(version)
        self.rows.append({"il": 3, "param": self.name("u")})
        self.rows.append({"il": 4, "param": self.name("v")})
        self.change = lambda text: text

    def text(self):
        return self.change(super().text())

    def last(self, part, i=0):
        """A record of the inductive block written last."""
        return self.rows[-1]["inductive"][part][i]

    def eq(self, **change):
        X, x, y, Su = v("X"), v("x"), v("y"), ("sort", 3)
        self.block([("Eq", pi("X", Su, pi("x", X, pi("y", X, PROP))),
                     [("Eq.refl", pi("X", Su, pi("x", X, app(("cl", "Eq", [3]), X, x, x))))])], params=2, lps=("u",))
        t = self.last("types")
        if self.version >= "3.2":
            t.update(isK=True, hasEta=False, hasProjections=False, hasLargeElim=True)
        t.update(change)

    def quot(self, names=QUOT, called=None, **change):
        X, Y, r, f, x, y, M = (v(s) for s in "XYrfxyM")
        Su, Sv = ("sort", 3), ("sort", 4)
        made = Su
        if self.version >= "3.2":
            if not any(row.get("il") == 5 for row in self.rows):
                self.rows.append({"il": 5, "max": [1, 3]})
            made = ("sort", 5)
        rel = pi("_", X, pi("_", X, PROP))
        Q = app(("cl", "Quot", [3]), X, r)
        same = app(("cl", "Eq", [4]), Y, app(f, x), app(f, y))
        types = {
            "Quot": (["u"], pi("X", Su, pi("r", rel, made)), "type"),
            "Quot.mk": (["u"], pi("X", Su, pi("r", rel, pi("x", X, Q))), "ctor"),
            "Quot.lift": (["u", "v"], pi("X", Su, pi("r", rel, pi("Y", Sv, pi("f", pi("_", X, Y), pi(
                "h", pi("x", X, pi("y", X, pi("_", app(r, x, y), same))), pi("_", Q, Y)))))), "lift"),
            "Quot.ind": (["u"], pi("X", Su, pi("r", rel, pi("M", pi("_", Q, PROP), pi(
                "h", pi("x", X, app(M, app(("cl", "Quot.mk", [3]), X, r, x))), pi("q", Q, app(M, v("q"))))))), "ind")}
        for n in names:
            lps, ty, kind = types[n]
            d = dict(name=self.name(called or n), levelParams=[self.name(s) for s in lps], type=self.term(ty), kind=kind)
            d.update(change)
            self.rows.append({"quot": d})

    def plain(self, kind, name, ty=TYPE, value=PROP, safety="safe"):
        d = dict(name=self.name(name), type=self.term(ty), levelParams=[])
        if kind != "axiom":
            d.update(value=self.term(value), all=[d["name"]])
        if kind == "def":
            d.update(hints="abbrev", safety=safety)
        elif kind != "thm":
            d.update(isUnsafe=safety != "safe")
        self.rows.append({kind: d})

    # N is a copy of Nat, P a structure of two fields with its recursor
    def numbers(self):
        self.block([("N", TYPE, [("N.z", N), ("N.s", pi("n", N, N))])], rec=True)

    def pairs(self):
        self.structure("P", A)
        if self.version < "3.2":
            t = self.last("types")
            for k in ("hasEta", "hasLargeElim", "hasProjections", "isImpredicative", "isK"):
                del t[k]
            t["isReflexive"] = False


def quotients():
    yield "nothing stated", lambda f: f.eq()
    yield "all four", lambda f: (f.eq(), f.quot())
    yield "without Eq", lambda f: f.quot()
    yield "Eq is unsafe", lambda f: (f.eq(isUnsafe=True), f.quot())
    for n in QUOT:
        rest = [m for m in QUOT if m != n]
        yield "only " + n, lambda f, n=n: (f.eq(), f.quot([n]))
        yield "all but " + n, lambda f, rest=rest: (f.eq(), f.quot(rest))
        yield n + " after the others", lambda f, n=n, rest=rest: (f.eq(), f.quot(rest), f.quot([n]))
        for what, change in (("kind", dict(kind="type")), ("kind lift", dict(kind="lift")), ("levels", dict(levelParams=[])),
                             ("type", dict(type=0))):
            yield "%s with another %s" % (n, what), lambda f, n=n, ch=change: (
                f.eq(), f.quot(), [r["quot"] for r in f.rows if "quot" in r][QUOT.index(n)].update(ch))
        for kind, safety in (("def", "safe"), ("def", "unsafe"), ("def", "partial"), ("axiom", "safe"), ("axiom", "unsafe"),
                             ("opaque", "safe"), ("opaque", "unsafe"), ("thm", "safe")):
            ty, value = (c("H"), c("p")) if kind == "thm" else (TYPE, PROP)
            label = "%s is a %s %s" % (n, safety, kind)
            yield label, lambda f, n=n, k=kind, s=safety, t=ty, x=value: f.plain(k, n, t, x, s)
            yield label + ", the others are stated", lambda f, n=n, k=kind, s=safety, t=ty, x=value, rest=rest: (
                f.eq(), f.quot(rest), f.plain(k, n, t, x, s))
        for unsafe in (False, True):
            word = "an unsafe" if unsafe else "a"
            yield "%s is %s type" % (n, word), lambda f, n=n, u=unsafe: (
                f.block([(n, TYPE, [])]), f.last("types").update(isUnsafe=u))
            yield "%s is %s constructor" % (n, word), lambda f, n=n, u=unsafe: (
                f.block([("X", TYPE, [(n, c("X"))])]), f.last("ctors").update(isUnsafe=u))
    yield "a type Quot with a constructor Quot.mk", lambda f: f.block([("Quot", TYPE, [("Quot.mk", c("Quot"))])])
    yield "a type Quot with a constructor Quot.other", lambda f: f.block([("Quot", TYPE, [("Quot.other", c("Quot"))])])
    yield "a type Quot in a block", lambda f: f.block([("X", TYPE, []), ("Quot", TYPE, [])])
    for key, value in (("numIndices", 1), ("numNested", 1), ("isRec", True)):
        yield "a type Quot with a wrong " + key, lambda f, k=key, x=value: (
            f.block([("Quot", TYPE, [])]), f.last("types").update({k: x}))
    yield "another name alone", lambda f: (f.eq(), f.quot(["Quot"], called="Foo"))
    yield "another name without Eq", lambda f: f.quot(["Quot"], called="Foo")
    yield "another name and all four", lambda f: (f.eq(), f.quot(), f.quot(["Quot"], called="Foo"))
    yield "another name and Quot.mk", lambda f: (f.eq(), f.quot(["Quot"], called="Foo"), f.quot(["Quot.mk"]))
    related = lam("x", A, lam("y", A, c("H")))
    yield "Quot.mk is an unsafe def, and used", lambda f: (
        f.eq(), f.quot([m for m in QUOT if m != "Quot.mk"]), f.plain("def", "Quot.mk", safety="unsafe"),
        f.define("after", app(("cl", "Quot", [1]), A, related), app(("cl", "Quot.mk", [1]), A, related, a)))


def theorems():
    """Lean 4.37 unfolds them, and Lean 4.38 does not."""
    H, p, W, E = c("H"), c("p"), c("W"), lambda x: app(("cl", "Eq", [1]), A, x, a)
    refl = app(("cl", "Eq.refl", [1]), A, a)
    related = lam("x", H, lam("y", H, H))
    Q, f_ = app(("cl", "Quot", [0]), H, related), lam("x", H, a)
    respects = lam("x", H, lam("y", H, lam("h", app(related, v("x"), v("y")), refl)))
    for kind in ("def", "thm"):
        yield "an element of a quotient is a " + kind, lambda f, kind=kind: (
            f.eq(), f.quot(), f.plain(kind, "q", Q, app(("cl", "Quot.mk", [0]), H, related, p)),
            f.plain("thm", "same", E(app(("cl", "Quot.lift", [0, 1]), H, related, A, f_, respects, c("q"))), refl))

        def major(f, kind=kind):
            if f.version >= "3.2": return False      # there W has no elimination into types
            f.eq()
            f.block([("W", PROP, [("W.mk", pi("h", H, W))])])
            block = f.rows.pop()                     # the terms of its recursor go before it
            first = lambda make, body: make("M", pi("t", W, ("sort", 3)), make("m", pi("h", H, app(v("M"), app(c("W.mk"), v("h")))), body))
            block["inductive"]["recs"] = [dict(
                all=[f.name("W")], isUnsafe=False, k=False, levelParams=[f.name("u")], name=f.name("W.rec"), numIndices=0, numMinors=1,
                numMotives=1, numParams=0, type=f.term(first(pi, pi("t", W, app(v("M"), v("t"))))),
                rules=[dict(ctor=f.name("W.mk"), nfields=1, rhs=f.term(first(lam, lam("h", H, app(v("m"), v("h"))))))])]
            f.rows.append(block)
            f.plain(kind, "w", W, app(c("W.mk"), p))
            f.plain("thm", "same", E(app(("cl", "W.rec", [1]), lam("t", W, A), lam("h", H, a), c("w"))), refl)
        yield "the major premise of a recursor is a " + kind, major


def fields():
    """One field of one record of a block. A change is a value or takes the file and the old value."""
    def changed(make, part, i, key, change, use):
        def go(f):
            make(f)
            row = f.rows.pop()   # names that the change brings come before it
            r = row["inductive"][part][i]
            if key not in r:
                return False
            r[key] = change(f, r[key]) if callable(change) else change
            f.rows.append(row)
            if use:
                use(f)
        return go

    def cases(what, make, part, i, use, changes):
        for label, key, change in changes:
            yield "%s: %s" % (what, label), changed(make, part, i, key, change, None)
            yield "%s: %s, used" % (what, label), changed(make, part, i, key, change, use)

    use_type = lambda f: f.define("after", pi("x", N, N), lam("x", N, app(c("N.s"), v("x"))))
    use_ctors = lambda f: f.define("after", pi("x", N, N), lam("x", N, app(c("N.s"), c("N.z"))))
    use_rec = lambda f: f.define("after", pi("s", P, A), lam("s", P, app(
        ("cl", "P.rec", [1]), lam("s", P, A), lam("x", A, lam("y", A, v("x"))), v("s"))))
    use_pair = lambda f: f.define("after", pi("x", N, c("M")), lam("x", N, app(c("M.m"), v("x"))))
    turned = lambda f, x: not x
    level = lambda f, x: [f.name("u")]

    yield from cases("a type", Records.numbers, "types", 0, use_type, [
        ("as it is", "isRec", True), ("numIndices", "numIndices", 1), ("numNested", "numNested", 1), ("isRec", "isRec", False),
        ("unsafe", "isUnsafe", True), ("numParams", "numParams", 1), ("no `all`", "all", []), ("itself twice", "all", lambda f, x: x + x),
        ("an axiom for itself", "all", lambda f, x: [f.name("A")]), ("an axiom as well", "all", lambda f, x: x + [f.name("A")]),
        ("a type that is not there", "all", lambda f, x: x + [f.name("zz")]),
        ("a constructor less", "ctors", lambda f, x: x[:1]), ("constructors turned round", "ctors", lambda f, x: x[::-1]),
        ("a constructor twice", "ctors", lambda f, x: x + x[:1]), ("a constructor that is not there", "ctors", lambda f, x: x + [f.name("zz")]),
        ("a level parameter", "levelParams", level), ("isReflexive", "isReflexive", turned), ("isK", "isK", turned), ("hasEta", "hasEta", turned),
        ("hasProjections", "hasProjections", turned), ("hasLargeElim", "hasLargeElim", turned), ("isImpredicative", "isImpredicative", turned)])
    for i in (0, 1):
        ctor = "constructor %d" % i
        yield from cases(ctor, Records.numbers, "ctors", i, use_ctors, [
            ("unsafe", "isUnsafe", True), ("cidx", "cidx", 5), ("numParams", "numParams", 1), ("numFields", "numFields", 3),
            ("of an axiom", "induct", lambda f, x: f.name("A")), ("of nothing", "induct", lambda f, x: f.name("zz")),
            ("a level parameter", "levelParams", level), ("another type", "type", lambda f, x: f.term(A))])
        for more in (dict(cidx=5), dict(numParams=1), dict(numFields=3), dict(induct=0)):
            yield "%s: unsafe, and %s" % (ctor, *more), lambda f, i=i, more=more: (f.numbers(), f.last("ctors", i).update(isUnsafe=True, **more))

        def replaced(f, i, unsafe):
            f.numbers()
            k = f.rows[-1]["inductive"]["ctors"].pop(i)
            if unsafe is not None:
                f.rows.append({"axiom": dict(name=k["name"], type=k["type"], levelParams=[], isUnsafe=unsafe)})
        yield ctor + ": missing", lambda f, i=i, go=replaced: go(f, i, None)
        yield ctor + ": an axiom", lambda f, i=i, go=replaced: go(f, i, False)
        yield ctor + ": an unsafe axiom", lambda f, i=i, go=replaced: go(f, i, True)

    two = lambda f: f.block([("N", TYPE, [("N.z", N)]), ("M", TYPE, [("M.m", pi("n", N, c("M")))])])
    for i in (0, 1):
        yield from cases("type %d of two" % i, two, "types", i, use_pair, [
            ("a level parameter", "levelParams", level), ("numParams", "numParams", 1), ("only the first in `all`", "all", lambda f, x: x[:1]),
            ("only the second in `all`", "all", lambda f, x: x[1:]), ("`all` turned round", "all", lambda f, x: x[::-1]),
            ("unsafe", "isUnsafe", True), ("isRec", "isRec", True), ("numNested", "numNested", 1)])

    changes = [("k", "k", True), ("numMinors", "numMinors", 2), ("numMotives", "numMotives", 2), ("numParams", "numParams", 1),
               ("numIndices", "numIndices", 1), ("no `all`", "all", []), ("no level parameter", "levelParams", []),
               ("another level parameter", "levelParams", lambda f, x: [f.name("v")]), ("another type", "type", lambda f, x: f.term(TYPE)),
               ("no rules", "rules", []), ("another name", "name", lambda f, x: f.name("P.other")), ("the name of no type", "name", lambda f, x: f.name("Z.rec"))]
    yield from cases("a recursor", Records.pairs, "recs", 0, use_rec, [("as it is", "k", False), ("unsafe", "isUnsafe", True)] + changes)
    yield from cases("an unsafe recursor", lambda f: (f.pairs(), f.last("recs").update(isUnsafe=True)), "recs", 0, use_rec, changes)
    for use in (None, use_rec):
        tail = ", used" if use else ""
        for unsafe in (None, False, True):
            def other(f, unsafe=unsafe, use=use):
                f.pairs()
                k = f.rows[-1]["inductive"]["recs"].pop()
                if unsafe is not None:
                    f.rows.append({"axiom": dict(name=k["name"], type=k["type"], levelParams=k["levelParams"], isUnsafe=unsafe)})
                if use:
                    use(f)
            yield "a recursor: %s%s" % ({None: "missing", False: "an axiom", True: "an unsafe axiom"}[unsafe], tail), other
        for more in ((), ("ctors",), ("recs",), ("ctors", "recs")):
            yield "an unsafe type, and its %s%s" % (" and ".join(more) or "rest safe", tail), lambda f, more=more, use=use: (
                f.pairs(), [f.last(part).update(isUnsafe=True) for part in ("types", *more)], use and use(f))


def rows():
    """How the rows are written."""
    def write(change):
        def go(f):
            f.define("x1", A, a)
            f.plain("opaque", "x2", A, a)
            def once(text):
                new = change(text)
                assert new != text
                return new
            f.change = once
        return go

    def last(old, new):
        return write(lambda t: t[:t.rindex(old)] + new + t[t.rindex(old) + len(old):])

    def first(old, new):
        return write(lambda t: re.sub(old, new, t, count=1))

    for key in ("str", "succ", "const", "forallE", "sort", "axiom", "def", "inductive", "bvar", "app", "lam"):
        yield "%s: an unknown key beside it" % key, first(r'"%s":' % key, r'"zzz":1,"%s":' % key)
        if key not in ("succ", "sort", "bvar"):   # these are plain numbers
            yield "%s: an unknown key in it" % key, first(r'"%s":\{' % key, r'"%s":{"zzz":[1,{"a":"b"}],' % key)
    yield "app: a key of another kind in it", first(r'"fn":', '"idx":3,"fn":')
    yield "def: a key of another kind in it", first(r'"hints":', '"rules":[],"hints":')
    for kind in ("ie", "in", "il"):
        def again(f, kind=kind, step=0):
            f.define("x1", A, a)
            n = max(r[kind] for r in f.rows if kind in r)
            row = next(r for r in f.rows if r.get(kind) == n)
            f.rows.insert(f.rows.index(row) + 1, {**row, kind: n + step})
        yield "a gap in the numbers of " + kind, lambda f, go=again: go(f, step=7)
        yield "a number twice, " + kind, again
    for label, change in (
            ("def: a key missing", last(',"safety":"safe"', "")), ("def: a number for a truth value", last('"isUnsafe":false', '"isUnsafe":0')),
            ("def: a key twice", last('"safety":"safe"', '"safety":"safe","safety":"safe"')),
            ("def: a key twice, first another value", last('"safety":"safe"', '"safety":"unsafe","safety":"safe"')),
            ("def: a height", last('"hints":"abbrev"', '"hints":{"regular":1}')), ("def: a height and more", last('"hints":"abbrev"', '"hints":{"regular":1,"x":2}')),
            ("def: a height beyond 32 bits", last('"hints":"abbrev"', '"hints":{"regular":4294967296}')), ("def: other hints", last('"hints":"abbrev"', '"hints":"no"')),
            ("opaque: isUnsafe missing", last(',"isUnsafe":false', "")),
            ("a number with an exponent", first(r'"type":(\d+)', r'"type":\1e0')), ("a number with a fraction", first(r'"type":(\d+)', r'"type":\1.0')),
            ("a number with both", write(lambda t: re.sub(r'"fn":(\d+)', lambda m: '"fn":0.%se%d' % (m[1], len(m[1])), t, count=1))),
            ("a number with a leading zero", first(r'"type":(\d+)', r'"type":0\1')), ("a number with a plus", first(r'"type":(\d+)', r'"type":+\1')),
            ("minus zero", first(r'"pre":0', '"pre":-0')), ("a comma too many", first(r'"type":(\d+)', r'"type":\1,')),
            ("a name that is a number", first('"str":"Q"', '"str":7')), ("a tab in a name", first('"str":"Q"', '"str":"Q\t"')),
            ("an escaped tab in a name", first('"str":"Q"', r'"str":"Q\\t"')), ("an escape that does not exist", first('"str":"Q"', r'"str":"Q\\x"')),
            ("a high surrogate alone", first('"str":"Q"', r'"str":"Q\\ud800"')), ("a low surrogate alone", first('"str":"Q"', r'"str":"Q\\udc00"')),
            ("a high surrogate before a letter", first('"str":"Q"', r'"str":"Q\\ud800\\u0041"')),
            ("a pair of surrogates", first('"str":"Q"', r'"str":"Q\\ud835\\udd38"')), ("an escaped zero", first('"str":"Q"', r'"str":"Q\\u0000"')),
            ("spaces everywhere", write(lambda t: t.replace(":", " : ").replace(",", " ,\t"))), ("CR LF", write(lambda t: t.replace("\n", "\r\n"))),
            ("an empty line", write(lambda t: t.replace("\n", "\n\n", 3))), ("an empty line at the end", write(lambda t: t + "\n")),
            ("no newline at the end", write(lambda t: t[:-1])), ("a row that is a list", write(lambda t: t + "[]\n")), ("a row of nothing", write(lambda t: t + "{}\n")),
            ("a row of another kind", write(lambda t: t + '{"other":1}\n')), ("two headers", write(lambda t: t[:t.index("\n") + 1] + t)),
            ("a header with a key twice", write(lambda t: t.replace('{"meta":{', '{"meta":{"x":1,"x":2,', 1))),
            ("a header with a fraction", write(lambda t: t.replace('{"meta":{', '{"meta":{"x":1.5,', 1))),
            ("a header with half a surrogate pair", write(lambda t: t.replace('{"meta":{', '{"meta":{"x":"\\ud800",', 1))),
            ("a header with a comma too many", write(lambda t: t.replace('{"meta":{', '{"meta":{,', 1))),
            ("a header and something else", write(lambda t: t.replace('{"meta":{', '{"x":1,"meta":{', 1))),
            ("a row after a bad one", write(lambda t: t + "{\n"))):
        yield label, change
    for data in ("{}", '{"a":1.5}', '{"a":1e5}', '{"a":-3}', '{"a":-0.5e-3}', '{"a":[true,null,"x"]}', '{"a":{"b":[]}}', "[]", "7", "null",
                 '{"a":1,"a":2}', '{"a":1,"\\u0061":2}', '{"a":[{"b":1,"c":2,"b":3}]}', '{"a":{"b":1},"c":{"b":1}}', '{"":""}'):
        def meta(f, data=data):
            n = f.term(a)
            f.terms["mdata"] = m = len(f.terms)
            f.rows.append({"ie": m, "mdata": {"data": 0, "expr": n}})
            f.define("x1", A, a)
            f.rows[-1]["def"]["value"] = m
            f.change = lambda t: t.replace('"data":0', '"data":' + data)
        yield "metadata " + data, meta
    for digits in ("10", "010", "1_0", "1__0", "_10", "10_", "0_1", "0_0", "1_000_000_000_000_000_000_000", "", "_", "+1", "-1", " 1", "1 ", "0x10", "1e3", "\u0661"):
        def number(f, digits=digits):
            f.block([("Nat", TYPE, [("Nat.zero", c("Nat")), ("Nat.succ", pi("n", c("Nat"), c("Nat")))])], rec=True)
            f.define("x1", c("Nat"), c("Nat.zero"))
            f.terms["number"] = n = len(f.terms)
            f.rows.insert(-1, {"ie": n, "natVal": digits})
            f.rows[-1]["def"]["value"] = n
        yield "the number %r" % digits, number


def cases():
    for title, part in (("quotient", quotients), ("theorem", theorems), ("block", fields), ("row", rows)):
        for name, make in part():
            yield title + ": " + name, make


def main():
    args = [x for x in sys.argv[1:] if not x.startswith("-")]
    binary, oracles = os.path.abspath(args[0]), [os.path.abspath(x) for x in args[1:3]]
    write, verbose = "--write" in sys.argv, "-v" in sys.argv
    assert not write or len(oracles) == 2, "--write takes both oracles"
    listed = {}
    if not write:
        with open(LIST) as f:
            for line in f:
                listed[line[5:].rstrip("\n")] = line[0] + line[2]
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    modes = [("1", {}), ("4", {}), ("1", {"PLU_FAST": "0"}), ("2", {"PLU_BOTH": "1"}), ("1", {"PLU_READER": "general"})]
    n = wrong = declined = 0
    seen, out = set(), []
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "case.ndjson")
        for name, make in cases():
            assert name not in seen, name
            seen.add(name)
            now = ""
            for k, version in enumerate(VERSIONS):
                f = Records(version)
                if make(f) is False:
                    now += "-"
                    continue
                with open(path, "w") as h:
                    h.write(f.text())
                got = {subprocess.run([binary, "-j", j, path], env={**env, **e}, stdin=subprocess.DEVNULL, capture_output=True).returncode
                       for j, e in modes}
                lean = None
                if len(oracles) > 1 - k:
                    r = subprocess.run([oracles[1 - k], "--silent", "--from-export", path], stdin=subprocess.DEVNULL, capture_output=True)
                    lean = "R" if r.returncode else "A"
                n += 1
                declined += got == {2}
                if write:
                    now += lean if got == {"AR".index(lean)} else lean.lower() if got == {2} else "x" if lean == "A" and got == {1} and "gap" in name else "!"
                    wrong += now[-1] == "!"
                    continue
                want = listed.get(name, "??")[k]
                good = {"A": got == {0}, "R": got == {1}, "a": got <= {0, 2}, "r": got <= {1, 2}, "x": got == {1}}.get(want, False)
                if lean and lean != {"x": "A"}.get(want, want.upper()):
                    good = False
                wrong += not good
                if not good or verbose:
                    print("%s %s %s: pluplu %s, listed %s%s" % ("ok " if good else "BAD", version[:3], name, "/".join(map(str, sorted(got))), want,
                                                               ", Lean " + lean if lean else ""))
            out.append("%s %s  %s\n" % (now[:1], now[1:], name))
    if not write and seen != set(listed):
        wrong += 1
        print("the list has other cases:", *sorted(seen ^ set(listed))[:5])
    if write:
        with open(LIST, "w") as f:
            f.writelines(out)
    print("%d files, %d declined, %d wrong" % (n, declined, wrong))
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
