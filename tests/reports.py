#!/usr/bin/env python3
"""Faults that people have reported about Lean's kernel and its checkers of export files.

usage: reports.py BINARY PRELUDES [JOBS] [options]

PRELUDES: the folder that tools/make-pins.sh writes, with prelude-4.37.1.ndjson
and prelude-4.38.0-rc1.ndjson.

For each report one or more small files that would show the fault. Every file is
written in both export formats if it can be: 3.1 is judged by the rules of Lean
4.37, 3.2 by those of Lean 4.38. The two letters after the name of a case say
what pluplu has to do, for 3.1 and then for 3.2:

  A  accept (an honest file, or one that Lean allows as well)
  a  accept or decline
  t  the same, or no verdict within the time limit
  R  not accept: the file proves something false, or a declaration is ill typed
  .  any verdict, as long as there is one: no crash, no endless run
  -  the format has no such case

Each file is run three times: as always, with both kernels (PLU_BOTH=1), and with
the reference kernel alone (PLU_FAST=0). None may accept what another rejects.

  --lean A B    also run leanchecker of Lean 4.38 (A) and 4.37 (B), and add the
                files that Lean has to write; "~~" marks a verdict not as Lean's
  --only WORD   the cases whose issue or name has the word
  --from ISSUE  begin at the first case of this issue
  --table       a line for every file, not only for those with something to say
  --keep DIR    leave the files there
"""
import json
from multiprocessing import Pool
import os
import subprocess
import sys
import tempfile
import time

sys.setrecursionlimit(1000000)
PRELUDE = {"3.1.0": "prelude-4.37.1.ndjson", "3.2.0": "prelude-4.38.0-rc1.ndjson"}
VERSIONS = ("3.1.0", "3.2.0")
LIMIT = 20    # seconds


# ---------------------------------------------------------------------------
# Terms. A level is a number, the name of a parameter, or ("max" | "imax", l, m), ("succ", l).

def C(name, *levels): return ("const", name, levels)
def v(x): return ("v", x)
def b(i): return ("bvar", i)
def sort(l): return ("sort", l)
def nat(n): return ("nat", n)
def s(text): return ("str", text)
def lam(x, t, body, bi="default"): return ("lam", x, t, body, bi)
def pi(x, t, body, bi="default"): return ("forallE", x, t, body, bi)
def let(x, t, val, body, nondep=False): return ("letE", x, t, val, body, nondep)
def proj(i, struct, of): return ("proj", i, struct, of)
def md(e): return ("mdata", e)


def app(f, *args):
    for x in args:
        f = ("app", f, x)
    return f


def pis(binders, body):
    for x, t in reversed(binders):
        body = pi(x, t, body)
    return body


def lams(binders, body):
    for x, t in reversed(binders):
        body = lam(x, t, body)
    return body


PROP, TYPE = sort(0), sort(1)
NAT, BOOL, TT, FF = C("Nat"), C("Bool"), C("Bool.true"), C("Bool.false")
FALSE, TRUE, INTRO = C("False"), C("True"), C("True.intro")
STRING = C("String")


def arrow(*ts):
    t = ts[-1]
    for x in reversed(ts[:-1]):
        t = pi("_", x, t)
    return t


def eq(t, x, y, l=1): return app(C("Eq", l), t, x, y)
def refl(t, x, l=1): return app(C("Eq.refl", l), t, x)
def succ(x): return app(C("Nat.succ"), x)
def op(name, x, y): return app(C("Nat." + name), x, y)


# From h : true = false (or any two values told apart by the Bool-valued f) a proof of False.
def absurd_bool(h):
    motive = lams([("z", BOOL), ("_", eq(BOOL, TT, v("z")))], app(C("Bool.rec", 1), lam("_", BOOL, PROP), FALSE, TRUE, v("z")))
    return app(C("Eq.rec", 0, 1), BOOL, TT, motive, INTRO, FF, h)


class File:
    preludes = ""

    def __init__(self, version, prelude=True):
        self.version, self.new = version, version >= "3.2"
        self.rows = []
        self.names, self.levels, self.terms = {(): 0}, {0: 0}, {}
        self.nn, self.nl, self.ne = 1, 1, 0
        if prelude:
            old = self.load(os.path.join(self.preludes, PRELUDE[version]))
            self.rows, self.names, self.nn, self.nl, self.ne = list(old[0]), dict(old[1]), old[2], old[3], old[4]
        else:
            self.rows.append(json.dumps({"meta": {"format": {"version": version}}}, separators=(",", ":")))

    cache = {}

    @classmethod
    def load(cls, path):
        if path not in cls.cache:
            rows, names, back, nn, nl, ne = [], {(): 0}, {0: ()}, 1, 1, 0
            with open(path) as f:
                for line in f:
                    rows.append(line.rstrip("\n"))
                    r = json.loads(line)
                    if "in" in r:
                        full = back[r["str"]["pre"]] + (r["str"]["str"],) if "str" in r else back[r["num"]["pre"]] + (r["num"]["i"],)
                        back[r["in"]] = full
                        names.setdefault(full, r["in"])
                        nn = r["in"] + 1
                    elif "il" in r:
                        nl = r["il"] + 1
                    elif "ie" in r:
                        ne = r["ie"] + 1
            cls.cache[path] = (rows, names, nn, nl, ne)
        return cls.cache[path]

    def emit(self, row):
        self.rows.append(row if isinstance(row, str) else json.dumps(row, separators=(",", ":")))

    # A name is a text with dots, or a tuple of texts and numbers.
    def name(self, n):
        if isinstance(n, str):
            n = tuple(n.split(".")) if n else ()
        if n not in self.names:
            pre = self.name(n[:-1])
            kind = {"str": {"pre": pre, "str": n[-1]}} if isinstance(n[-1], str) else {"num": {"i": n[-1], "pre": pre}}
            self.names[n] = self.nn
            self.emit({"in": self.nn, **kind})
            self.nn += 1
        return self.names[n]

    def level(self, l):
        if l not in self.levels:
            if isinstance(l, int):
                row = {"succ": self.level(l - 1)}
            elif isinstance(l, str):
                row = {"param": self.name(l)}
            elif l[0] == "succ":
                row = {"succ": self.level(l[1])}
            else:
                row = {l[0]: [self.level(l[1]), self.level(l[2])]}
            self.levels[l] = self.nl
            self.emit({"il": self.nl, **row})
            self.nl += 1
        return self.levels[l]

    def row(self, key, data):
        k = (key, json.dumps(data, sort_keys=True))
        if k not in self.terms:
            self.terms[k] = self.ne
            self.emit({"ie": self.ne, key: data})
            self.ne += 1
        return self.terms[k]

    def term(self, t, scope=()):
        k = t[0]
        if k == "v":
            return self.row("bvar", scope.index(t[1]))
        if k in ("bvar", "ie"):
            return self.row("bvar", t[1]) if k == "bvar" else t[1]
        if k == "const":
            return self.row("const", {"name": self.name(t[1]), "us": [self.level(l) for l in t[2]]})
        if k == "sort":
            return self.row("sort", self.level(t[1]))
        if k == "nat":
            return self.row("natVal", str(t[1]))
        if k == "str":
            return self.row("strVal", t[1])
        if k == "mdata":
            return self.row("mdata", {"data": {}, "expr": self.term(t[1], scope)})
        if k == "app":
            args = []
            while t[0] == "app":
                args.append(t[2])
                t = t[1]
            f = self.term(t, scope)
            for x in reversed(args):
                f = self.row("app", {"arg": self.term(x, scope), "fn": f})
            return f
        if k in ("lam", "forallE"):
            return self.row(k, {"binderInfo": t[4], "name": self.name(t[1]), "type": self.term(t[2], scope),
                                "body": self.term(t[3], (t[1],) + scope)})
        if k == "letE":
            return self.row(k, {"name": self.name(t[1]), "type": self.term(t[2], scope), "value": self.term(t[3], scope),
                                "body": self.term(t[4], (t[1],) + scope), "nondep": t[5]})
        if k == "proj":
            return self.row(k, {"idx": t[1], "struct": self.term(t[2], scope), "typeName": self.name(t[3])})
        raise ValueError(k)

    # Declarations
    def thm(self, name, ty, value, lps=(), all=None):
        n = self.name(name)
        d = dict(all=[self.name(x) for x in all] if all else [n], levelParams=[self.name(x) for x in lps], name=n,
                 type=self.term(ty), value=self.term(value))
        self.emit({"thm": d})

    def define(self, name, ty, value, lps=(), hints="abbrev", safety="safe"):
        n = self.name(name)
        self.emit({"def": dict(all=[n], hints=hints, levelParams=[self.name(x) for x in lps], name=n, safety=safety,
                               type=self.term(ty), value=self.term(value))})

    def opaque(self, name, ty, value, lps=(), unsafe=False):
        n = self.name(name)
        self.emit({"opaque": dict(all=[n], isUnsafe=unsafe, levelParams=[self.name(x) for x in lps], name=n,
                                  type=self.term(ty), value=self.term(value))})

    def axiom(self, name, ty, lps=(), unsafe=False):
        n = self.name(name)
        self.emit({"axiom": dict(isUnsafe=unsafe, levelParams=[self.name(x) for x in lps], name=n, type=self.term(ty))})

    def ind(self, types, lps=(), np=0, nested=0, recs=(), change=None, rec=None):
        """types: (name, type, [(constructor, type)], {flag: value}); flags that are not given are Lean's."""
        members = [t[0] for t in types]

        def mentions(t):
            if t[0] == "const":
                return t[1] in members
            return any(mentions(x) for x in t[1:] if isinstance(x, tuple) and x and isinstance(x[0], str))

        def fields(t):
            out = []
            while t[0] == "forallE":
                out.append(t[2])
                t = t[3]
            return out
        if rec is None:
            rec = any(mentions(x) for t in types for _, ty in t[2] for x in fields(ty)[np:])
        ids, all_ = [self.name(x) for x in lps], [self.name(x) for x in members]
        rows, ctors = [], []
        for t in types:
            name, ty, cs = t[:3]
            over = dict(t[3]) if len(t) > 3 else {}
            end = ty
            while end[0] == "forallE":
                end = end[3]
            prop = end == PROP
            ni = len(fields(ty)) - np
            row = dict(all=all_, ctors=[self.name(c[0]) for c in cs], isRec=rec, isUnsafe=False, levelParams=ids, name=self.name(name),
                       numIndices=ni, numNested=nested, numParams=np, type=self.term(ty))
            if self.new:
                imp = over.pop("isImpredicative", False)
                k = over.pop("isK", prop and not imp and len(types) == 1 and len(cs) == 1 and len(fields(cs[0][1])) == np)
                pr = over.pop("hasProjections", len(cs) == 1 and ni == 0 and not imp)
                eta = over.pop("hasEta", pr and not rec)
                large = over.pop("hasLargeElim", not prop or (len(types) == 1 and (not cs or k or eta)))
                over.pop("isReflexive", None)
                row.update(hasEta=eta, hasLargeElim=large, hasProjections=pr, isImpredicative=imp, isK=k)
            else:
                for x in ("isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"):
                    over.pop(x, None)
                row["isReflexive"] = over.pop("isReflexive", False)
            row.update(over)
            rows.append(row)
            for i, c in enumerate(cs):
                d = dict(cidx=i, induct=self.name(name), isUnsafe=False, levelParams=ids, name=self.name(c[0]),
                         numFields=len(fields(c[1])) - np, numParams=np, type=self.term(c[1]))
                d.update(c[2] if len(c) > 2 else {})
                ctors.append(d)
        made = []
        for r in recs:
            r = dict(r)
            d = dict(all=all_, isUnsafe=False, k=r.get("k", False), levelParams=[self.name(x) for x in r["lps"]], name=self.name(r["name"]),
                     numIndices=r.get("ni", 0), numMinors=r["minors"], numMotives=r.get("motives", 1), numParams=np, type=self.term(r["type"]),
                     rules=[dict(ctor=self.name(c), nfields=nf, rhs=self.term(rhs)) for c, nf, rhs in r["rules"]])
            made.append(d)
        block = {"types": rows, "ctors": ctors, "recs": made}
        if change:
            change(block, self)
        self.emit({"inductive": block})

    def quot(self, kind, name=None, lps=None, ty=None):
        X, Y, r, f, x, y, M = (v(z) for z in "XYrfxyM")
        made = sort(("max", 1, "u")) if self.new else sort("u")
        rel = arrow(X, X, PROP)
        Q = app(C("Quot", "u"), X, r)
        types = {
            "type": ("Quot", ["u"], pis([("X", sort("u")), ("r", rel)], made)),
            "ctor": ("Quot.mk", ["u"], pis([("X", sort("u")), ("r", rel), ("x", X)], Q)),
            "lift": ("Quot.lift", ["u", "v"], pis([("X", sort("u")), ("r", rel), ("Y", sort("v")), ("f", arrow(X, Y)), (
                "h", pis([("x", X), ("y", X), ("_", app(r, x, y))], app(C("Eq", "v"), Y, app(f, x), app(f, y)))), ("_", Q)], Y)),
            "ind": ("Quot.ind", ["u"], pis([("X", sort("u")), ("r", rel), ("M", arrow(Q, PROP)), (
                "h", pi("x", X, app(M, app(C("Quot.mk", "u"), X, r, x)))), ("q", Q)], app(M, v("q"))))}
        n, ps, t = types[kind]
        self.emit({"quot": dict(kind=kind, levelParams=[self.name(z) for z in (lps or ps)], name=self.name(name or n),
                                type=self.term(ty or t))})

    def quots(self):
        for k in ("type", "ctor", "lift", "ind"):
            self.quot(k)

    def small(self):
        """False, True, Bool, Nat and Eq, for files without the prelude."""
        self.ind([("False", PROP, [])])
        self.ind([("True", PROP, [("True.intro", TRUE)])])
        self.ind([("Bool", TYPE, [("Bool.false", BOOL), ("Bool.true", BOOL)])])
        self.ind([("Nat", TYPE, [("Nat.zero", NAT), ("Nat.succ", arrow(NAT, NAT))])])
        self.eq_type()

    def eq_type(self):
        X, x = v("X"), v("x")
        self.ind([("Eq", pis([("X", sort("u")), ("x", X), ("y", X)], PROP),
                   [("Eq.refl", pis([("X", sort("u")), ("x", X)], app(C("Eq", "u"), X, x, x)))])], lps=("u",), np=2)

    def text(self):
        return "\n".join(self.rows) + "\n"


CASES = []


def case(issue, label, want, prelude=True):
    def add(fn):
        CASES.append((issue, label, want.split(), prelude, fn))
        return fn
    return add


def many(issue, want, table, prelude=True):
    """Cases that differ in one argument: {label: argument} or {label: (argument, verdicts)}."""
    def add(fn):
        for label, x in table.items():
            w = want
            if isinstance(x, tuple) and len(x) == 2 and isinstance(x[1], str) and len(x[1].split()) == 2 and all(y in ("A", "a", "t", "R", ".", "-") for y in x[1].split()):
                x, w = x
            CASES.append((issue, label, w.split(), prelude, lambda f, x=x: fn(f, x)))
        return fn
    return add


# ---------------------------------------------------------------------------
# Something false gets accepted

def not_equal(f, ty, x, y, proof=None, name="bad", l=1):
    """A theorem x = y whose proof is rfl."""
    f.thm(name, eq(ty, x, y, l), proof or refl(ty, x, l))


# lean4 16730: a member of a mutual block says that its index is a parameter. The
# projection of the first field then has the index in its type.
def pb2(f, change, names=("PA2", "PB2")):
    A2, B2 = names
    field = [("b", BOOL), ("h", eq(BOOL, v("b"), FF))]
    types = [(A2, TYPE, [(A2 + ".mk", C(A2))]), (B2, arrow(BOOL, TYPE), [(B2 + ".mk", pis(field, app(C(B2), TT)))])]
    if not A2:
        types = types[1:]
    f.ind(types, change=change)
    f.define("px", app(C(B2), TT), app(C(B2 + ".mk"), FF, refl(BOOL, FF)))
    f.thm("tf", eq(BOOL, TT, FF), proj(0, C("px"), B2))
    f.thm("boom", FALSE, absurd_bool(C("tf")))


@many("16730", "R R", {
    "numParams 1, numIndices 0 in the second type": dict(numParams=1, numIndices=0),
    "the same with projections and eta": dict(numParams=1, numIndices=0, hasProjections=True, hasEta=True),
    "numIndices 0 alone": dict(numIndices=0),
    "numIndices 0 with projections and eta": dict(numIndices=0, hasProjections=True, hasEta=True),
    "right numbers, projections and eta": dict(hasProjections=True, hasEta=True),
    "right numbers": {}})
def _(f, claims):
    def change(block, f):
        block["types"][-1].update({k: x for k, x in claims.items() if f.new or not k.startswith("has")})
    pb2(f, change)


@case("16730", "constructor and type both with numParams 1", "R R")
def _(f):
    def change(block, f):
        block["types"][1].update(numParams=1, numIndices=0)
        block["ctors"][1].update(numParams=1, numFields=1)
    pb2(f, change)


@case("16730", "a single type with numParams 1", "R R")
def _(f):
    def change(block, f):
        block["types"][0].update(numParams=1, numIndices=0)
        if f.new:
            block["types"][0].update(hasProjections=True, hasEta=True)
    pb2(f, change, ("", "PB2"))


@case("16730", "the wrong numbers in both types", "R R")
def _(f):
    def change(block, f):
        for t in block["types"]:
            t.update(numParams=1, numIndices=0)
    pb2(f, change)


# lean4 16489: a loose variable that is lost while the parameter is put in.
@case("16489", "loose variable in a constructor with a parameter", "R R")
def _(f):
    f.ind([("T", pi("a", TYPE, TYPE), [("T.mk", pi("a", TYPE, pi("y", b(1), app(C("T"), b(1)))))])], np=1)


@case("16489", "the same with the parameter as the result", "R R")
def _(f):
    f.ind([("T", pi("a", TYPE, TYPE), [("T.mk", pi("a", TYPE, pi("y", b(1), app(C("T"), v("a")))))])], np=1)


@case("16489", "loose variable in the type itself", "R R")
def _(f):
    f.ind([("T", pi("a", TYPE, pi("i", b(1), TYPE)), [])], np=1)


@case("16489", "no loose variable", "A A")
def _(f):
    f.ind([("T", pi("a", TYPE, TYPE), [("T.mk", pi("a", TYPE, pi("y", v("a"), app(C("T"), v("a")))))])], np=1)


# lean4 16490: the auxiliary type of a nested occurrence has a name that the file can say.
def aux_named(f, J, mk, bad, order=1):
    f.ind([(J, pi("a", TYPE, TYPE), [(mk, pis([("a", TYPE), ("x", v("a"))], app(C(J), v("a"))))])], np=1)
    T = C("T")
    cs = [("T.mk", arrow(app(C(J), T), T)), ("T.bad", arrow(C(bad), T))][::order]
    f.ind([("T", TYPE, cs)], nested=1)


MACRO = ("_@", "M", "_hyg", 1)
for J_, bad_ in {"anonymous": [("_nested_1",), ("_nested", "_1"), ("_nested",), ("_nested", 1)],
                 "macro": [("_nested_1",) + MACRO, ("_nested",) + MACRO + ("_1",), ("_nested",) + MACRO[:-1] + ("1_1",),
                           ("_nested",) + MACRO + (1,), ("_nested",) + MACRO, ("_nested_1",), ("_nested_2",) + MACRO],
                 "plain": [("_nested", "J_1"), ("_nested", "J", "_1"), ("_nested", "J", 1), ("_nested", "J"), ("_nested_1", "J")]}.items():
    for i_, n_ in enumerate(bad_):
        for order_ in (1, -1):
            case("16490", "%s container, constructor on %s%s" % (J_, ".".join(map(str, n_)), "" if order_ == 1 else ", first"), "R R")(
                lambda f, J={"anonymous": (), "macro": MACRO, "plain": ("J",)}[J_], n=n_, o=order_:
                aux_named(f, J, ("AnonMk",) if not J else J + ("mk",), n, o))


@case("16490", "the same name as a type stated before", "A A")
def _(f):
    f.define(("_nested_1",) + MACRO, TYPE, NAT)
    aux_named(f, MACRO, MACRO + ("mk",), ("_nested_1",) + MACRO)


# lean4 16736: a parameter that the container does not use names a constructor of the block.
def phantom(f, inner, order=1):
    f.ind([("Foo", pi("a", TYPE, TYPE), [("Foo.mk", pi("a", TYPE, app(C("Foo"), v("a"))))])], np=1)
    T = C("T")
    f.ind([("T", TYPE, [("T.nil", T), ("T.mk", arrow(app(C("Foo"), inner), T))][::order])], nested=1)


@many("16736", "R R", {
    "a constructor": app(lam("_", C("T"), NAT), C("T.nil")),
    "its own constructor": app(lam("_", arrow(app(C("Foo"), C("T")), C("T")), NAT), C("T.mk")),
    "the recursor": app(C("T.rec", 2), lam("_", C("T"), TYPE), NAT, lam("_", app(C("Foo"), C("T")), NAT), C("T.nil")),
    "an unknown constant": app(lam("_", C("T"), NAT), C("nowhere")),
    "an ill-typed parameter": app(lam("_", C("T"), NAT), nat(3)),
    "a number as parameter, with the type": app(lam("_", arrow(C("T"), C("T")), nat(3)), lam("x", C("T"), v("x"))),
    "a right parameter": (app(lam("_", arrow(C("T"), C("T")), NAT), lam("x", C("T"), v("x"))), "A A")})
def _(f, inner):
    phantom(f, inner)


@case("16736", "a constructor, stated later", "R R")
def _(f):
    phantom(f, app(lam("_", C("T"), NAT), C("T.nil")), -1)


# lean4 16648, 16649: rules for structures while the constructors are still unknown.
@case("16648", "projection of a type of the same block", "R R")
def _(f):
    I1, I2 = C("I1"), C("I2")
    f.ind([("I1", TYPE, [("I1.mk", pi("x", I2, arrow(app(C("Fin"), succ(proj(0, v("x"), "I2"))), I1)))]),
           ("I2", TYPE, [("I2.mk", arrow(NAT, I2))])])


@case("16648", "the same, the structure first", "R R")
def _(f):
    I1, I2 = C("I1"), C("I2")
    f.ind([("I2", TYPE, [("I2.mk", arrow(NAT, I2))]),
           ("I1", TYPE, [("I1.mk", pi("x", I2, arrow(app(C("Fin"), succ(proj(0, v("x"), "I2"))), I1)))])])


@case("16648", "projection of the type itself", "R R")
def _(f):
    I2 = C("I2")
    f.ind([("I2", TYPE, [("I2.mk", pis([("n", NAT), ("x", I2)], arrow(app(C("Fin"), succ(proj(0, v("x"), "I2"))), I2)))])])


def leibniz(T): return pis([("P", arrow(T, PROP)), ("x", T), ("y", T), ("_", app(v("P"), v("x")))], app(v("P"), v("y")))
def leibniz_id(T): return lams([("P", arrow(T, PROP)), ("x", T), ("y", T), ("h", app(v("P"), v("x")))], v("h"))


@many("16649", "R R", {n: n for n in ("I2.c", "Nat.succ", "PUnit.unit", "True.intro", "False", "True", "id", "Nat.add", "propext", "I1.mk", "I1", "I2",
                                     "Nat.rec", "Quot.mk", "Eq.refl")})
def _(f, c2):
    I2 = C("I2")
    f.ind([("I1", arrow(NAT, TYPE), [("I1.mk", app(C("I1"), app(lam("_", leibniz(I2), nat(0)), leibniz_id(I2))))]),
           ("I2", TYPE, [(c2, I2)])])


@many("16649", "R R", {n + ", in one field": n for n in ("I2.c", "True.intro", "False", "id", "Nat.add")})
def _(f, c2):
    I1, I2 = C("I1"), C("I2")
    f.ind([("I1", TYPE, [("I1.mk", arrow(app(C("Fin"), app(lam("_", leibniz(I2), nat(1)), leibniz_id(I2))), I1))]), ("I2", TYPE, [(c2, I2)])])


# After the block a type with one constructor and no fields has only one element. Then it holds.
@case("16649", "the same statement after the block", "A A")
def _(f):
    f.ind([("I2", TYPE, [("I2.c", C("I2"))])])
    f.thm("ok", leibniz(C("I2")), leibniz_id(C("I2")))


@case("16649", "the same statement for a type with two constructors", "R R")
def _(f):
    f.thm("bad", leibniz(BOOL), leibniz_id(BOOL))


# lean4 14576, nanoda 47: the projection names another structure than the one it is taken of.
def two_pairs(f):
    f.ind([("S1", TYPE, [("S1.mk", arrow(NAT, BOOL, C("S1")))])])
    f.ind([("S2", TYPE, [("S2.mk", arrow(BOOL, NAT, C("S2")))])])
    f.define("s1", C("S1"), app(C("S1.mk"), nat(3), TT))


@many("14576", "R R", {
    "another structure": (BOOL, proj(0, C("s1"), "S2")),
    "another structure, right type": (NAT, proj(0, C("s1"), "S2")),
    "a definition": (NAT, proj(0, C("s1"), "s1")),
    "a constructor": (NAT, proj(0, C("s1"), "S1.mk")),
    "an unknown name": (NAT, proj(0, C("s1"), "S3")),
    "no name": (NAT, proj(0, C("s1"), ())),
    "Nat": (NAT, proj(0, nat(3), "Nat")),
    "field 2 of 2": (NAT, proj(2, C("s1"), "S1")),
    "right": ((NAT, proj(0, C("s1"), "S1")), "A A")})
def _(f, x):
    two_pairs(f)
    f.define("t", x[0], x[1])


@case("14576", "another structure with the same fields: equal by reduction", "R R")
def _(f):
    two_pairs(f)
    f.ind([("S3", TYPE, [("S3.mk", arrow(NAT, BOOL, C("S3")))])])
    f.thm("t", eq(NAT, proj(0, C("s1"), "S3"), nat(3)), refl(NAT, nat(3)))


@case("14576", "in the type of a constructor", "R R")
def _(f):
    two_pairs(f)
    f.ind([("K", TYPE, [("K.mk", arrow(app(C("Fin"), proj(1, C("s1"), "S2")), C("K")))])])


@case("14576", "in the type of a constructor of a mutual block", "R R")
def _(f):
    two_pairs(f)
    f.ind([("K", TYPE, [("K.mk", pi("x", C("L"), arrow(app(C("Fin"), proj(0, v("x"), "S1")), C("K"))))]), ("L", TYPE, [("L.mk", arrow(NAT, C("L")))])])


# lean4 13602, 12746, 13618: the number of the field wraps around.
def wrap(f, i, params, of="S1"):
    two_pairs(f)
    f.ind([("P1", pi("a", TYPE, TYPE), [("P1.mk", pis([("a", TYPE), ("n", NAT), ("m", NAT)], app(C("P1"), v("a"))))])], np=1)
    x = app(C("P1.mk"), BOOL, nat(0), nat(1)) if params else app(C("S1.mk"), nat(0), TT)
    return x


for i_ in (2**31, 2**31 + 1, 2**32 - 2, 2**32 - 1, 2**32, 2**32 + 1, 2**63 - 1, 2**63, 2**63 + 1, 2**64 - 1, 2**64, 2**64 + 1, 2**65, -1, "0", 0.0, True):
    for p_ in (0, 1):
        def _(f, i=i_, p=p_):
            x = wrap(f, i, p)
            S = "P1" if p else "S1"
            f.thm("bad", eq(NAT, proj(i, x, S), nat(1)), refl(NAT, nat(1)))
        case("13602", "field %r of a structure with %d parameters" % (i_, p_), "R R")(_)

        def _(f, i=i_, p=p_):
            x = wrap(f, i, p)
            S = "P1" if p else "S1"
            f.define("val", NAT, proj(i, x, S))
        case("13602", "definition by field %r with %d parameters" % (i_, p_), "R R")(_)


# lean4 14484 and 10577: variables that nothing binds, in every place.
for k_ in ("thm type", "thm value", "def type", "def value", "opaque type", "opaque value", "axiom type", "beta drops it", "let drops it",
           "field drops it", "unused let value", "in the type of an unused let"):
    def _(f, k=k_):
        x, t = b(0), eq(NAT, b(0), b(0))
        if k == "thm type":
            f.thm("bad", t, refl(NAT, b(0)))
        elif k == "thm value":
            f.thm("bad", TRUE, b(0))
        elif k == "def type":
            f.define("bad", x, INTRO)
        elif k == "def value":
            f.define("bad", TRUE, x)
        elif k == "opaque type":
            f.opaque("bad", x, INTRO)
        elif k == "opaque value":
            f.opaque("bad", TRUE, x)
        elif k == "axiom type":
            f.axiom("bad", x)
        elif k == "beta drops it":
            f.thm("bad", TRUE, app(lam("_", NAT, INTRO), b(0)))
        elif k == "let drops it":
            f.thm("bad", TRUE, let("_", NAT, b(5), INTRO))
        elif k == "field drops it":
            f.ind([("S1", TYPE, [("S1.mk", arrow(NAT, NAT, C("S1")))])])
            f.define("bad", NAT, proj(0, app(C("S1.mk"), nat(1), b(0)), "S1"))
        elif k == "unused let value":
            f.define("bad", arrow(NAT, NAT), lam("x", NAT, let("y", NAT, b(7), v("x"))))
        else:
            f.define("bad", arrow(NAT, NAT), lam("x", NAT, let("y", b(7), nat(0), v("x"))))
    case("14484", "loose variable: " + k_, "R R")(_)


@many("10492", "R R", {
    "too few levels, evaluated in a type": app(lam("_", NAT, NAT), app(C("Eq.rec"), nat(1))),
    "too many levels": C("Nat", 0),
    "too few levels": app(C("List"), NAT),
    "two levels for one": app(C("List", 0, 0), NAT),
    "undefined level": app(C("PUnit", "w")),
    "undefined level in an argument that beta drops": app(lam("_", sort(("succ", "w")), NAT), sort("w"))})
def _(f, t):
    f.define("bad", t if t[0] != "const" or t[1] != "Nat" else TYPE, nat(3) if t[0] != "const" or t[1] != "Nat" else t)


# lean4 1433: division of large numbers. 2^65 % (2^33 + 1) = 2^32 + 1.
@many("1433", "R R", {
    "2^65 % (2^33+1) = 1": ("mod", 2**65, 2**33 + 1, 1),
    "2^65 % (2^33+1) = 2^32+1": (("mod", 2**65, 2**33 + 1, 2**32 + 1), "A A"),
    "2^65 / (2^33+1)": (("div", 2**65, 2**33 + 1, 2**65 // (2**33 + 1)), "A A"),
    "2^65 / (2^33+1) one more": ("div", 2**65, 2**33 + 1, 2**65 // (2**33 + 1) + 1),
    "10^40 % (10^20+7)": (("mod", 10**40, 10**20 + 7, 10**40 % (10**20 + 7)), "A A"),
    "10^40 % (10^20+7) wrong": ("mod", 10**40, 10**20 + 7, 10**40 % (10**20 + 7) + 1),
    "(2^128-1) / (2^64-1)": (("div", 2**128 - 1, 2**64 - 1, 2**64 + 1), "A A"),
    "quotient digit too large at first": (("div", 2**192 - 1, 2**128 - 2**64 + 1, (2**192 - 1) // (2**128 - 2**64 + 1)), "A A"),
    "quotient digit too large at first, rest": (("mod", 2**192 - 1, 2**128 - 2**64 + 1, (2**192 - 1) % (2**128 - 2**64 + 1)), "A A"),
    "gcd": (("gcd", 2**70 * 3, 2**68 * 9, 2**68 * 3), "A A"),
    "gcd wrong": ("gcd", 2**70 * 3, 2**68 * 9, 2**68),
    "x % 0": (("mod", 2**70, 0, 2**70), "A A"),
    "x / 0": (("div", 2**70, 0, 0), "A A"),
    "x / 0 = x": ("div", 2**70, 0, 2**70),
    "sub below 0": (("sub", 2**70, 2**71, 0), "A A"),
    "nanoda 50: 5 >>> 2^35": (("shiftRight", 5, 2**35, 0), "A A"),
    "nanoda 50: 5 >>> 2^35 = 5": ("shiftRight", 5, 2**35, 5),
    "5 >>> 2^64": (("shiftRight", 5, 2**64, 0), "A A"),
    "5 >>> 2^64 = 5": ("shiftRight", 5, 2**64, 5),
    "5 >>> 64": (("shiftRight", 5, 64, 0), "A A"),
    "5 >>> 64 = 5": ("shiftRight", 5, 64, 5),
    "2^70 >>> 64": (("shiftRight", 2**70, 64, 64), "A A"),
    "1 <<< 64": (("shiftLeft", 1, 64, 2**64), "A A"),
    "1 <<< 64 = 1": ("shiftLeft", 1, 64, 1),
    "xor": (("xor", 2**70 + 5, 2**70 + 1, 4), "A A"),
    "land": (("land", 2**70 + 5, 7, 5), "A A"),
    "lor": (("lor", 2**70, 7, 2**70 + 7), "A A")})
def _(f, x):
    o, p, q, r = x
    not_equal(f, NAT, op(o, nat(p), nat(q)), nat(r), refl(NAT, nat(r)))


# lean4 15908, 188, nanoda 68: a file with its own Nat.add.
@many("15908", "R R", {
    "add is always 0, 2+2=4": (lams([("x", NAT), ("y", NAT)], nat(0)), 4),
    "add is always 0, 2+2=0": ((lams([("x", NAT), ("y", NAT)], nat(0)), 0), "a a"),
    "add is the first, 2+2=4": (lams([("x", NAT), ("y", NAT)], v("x")), 4)}, prelude=False)
def _(f, x):
    f.small()
    f.define("Nat.add", arrow(NAT, NAT, NAT), x[0])
    not_equal(f, NAT, op("add", nat(2), nat(2)), nat(x[1]), refl(NAT, nat(x[1])))


# nanoda 94, 37: a name with a dot in it is not the name of two parts.
@many("nanoda94", "R R", {"add": ("Nat.add",), "sub": ("Nat.sub",), "mul": ("Nat.mul",), "ble": ("Nat.ble",)})
def _(f, n):
    res = BOOL if n[0] == "Nat.ble" else NAT
    f.define(n, arrow(NAT, NAT, res), lams([("x", NAT), ("y", NAT)], FF if res == BOOL else nat(0)))
    want = {"Nat.add": nat(9), "Nat.sub": nat(3), "Nat.mul": nat(18), "Nat.ble": FF}[n[0]]
    if n[0] == "Nat.ble":
        not_equal(f, BOOL, app(C(n), nat(1), nat(2)), TT, refl(BOOL, TT))
    else:
        not_equal(f, NAT, app(C(n), nat(6), nat(3)), want, refl(NAT, want))


@case("nanoda94", "a type called Nat in one part of two", "R R")
def _(f):
    f.ind([(("Nat.zero",), TYPE, [])])
    not_equal(f, NAT, C(("Nat.zero",)), nat(0), refl(NAT, nat(0)))


# lean4 2672: Quot.lift of a bare Quot.mk.
@many("2672", ". .", {
    "Quot.mk without arguments": 0, "with one": 1, "with two": 2})
def _(f, n):
    f.quots()
    X, r = BOOL, lams([("x", BOOL), ("y", BOOL)], TRUE)
    args = [X, r, TT][:n]
    mk = app(C("Quot.mk", 1), *args)
    f.define("bad", NAT, app(C("Quot.lift", 1, 1), X, r, NAT, lam("_", BOOL, nat(0)),
                             lams([("x", BOOL), ("y", BOOL), ("_", TRUE)], refl(NAT, nat(0))), mk))


# lean4 17129: Quot.mk and Quot.lift are no quotient constants in this file.
@many("17129", "R R", {
    "Quot.lift is a function that returns True: = True": (("lift", TRUE), ". A"),
    "Quot.lift is a function that returns True: = False": ("lift", FALSE),
    "Quot.ind is a function that returns True: = False": ("ind", FALSE),
    "Quot.ind is a function that returns True: = True": (("ind", TRUE), ". A")})
def _(f, x):
    which, want = x
    # Quot.mk is a constructor with three arguments, so that the rule would fire.
    f.ind([("Q", TYPE, [("Quot.mk", arrow(PROP, PROP, NAT, C("Q")))])])
    args = [("a", PROP), ("b", PROP), ("c", PROP), ("g", arrow(NAT, PROP)), ("h", PROP), ("q", C("Q"))]
    if which == "ind":
        args = args[:4] + args[5:]
    f.define("Quot." + which, pis(args, PROP), lams(args, TRUE))
    vals = [TRUE, TRUE, TRUE, lam("_", NAT, FALSE), TRUE, app(C("Quot.mk"), TRUE, TRUE, nat(0))]
    if which == "ind":
        vals = vals[:4] + vals[5:]
    t = app(C("Quot." + which), *vals)
    f.thm("t", eq(PROP, t, want, 1), refl(PROP, want, 1))
# ---------------------------------------------------------------------------
# Forged records

def two(f, T, a, b_, ty=TYPE, large=True, rules=None, lps=("u",), **more):
    """A type with two constructors and its recursor, whose rules can be changed."""
    t, m = C(T), v("m")
    binders = [("m", pi("t", t, sort("u") if large else PROP)), ("x", app(m, C(a))), ("y", app(m, C(b_)))]
    bodies = rules(t, binders) if rules else [v("x"), v("y")]
    made = [(c, 0, lams(binders, body)) for c, body in zip((a, b_), bodies)]
    f.ind([(T, ty, [(a, t), (b_, t)])], recs=[dict(name=T + ".rec", lps=lps if large else (), minors=2, type=pis(
        binders, pi("t", t, app(m, v("t")))), rules=[] if f.new and not large else made)], **more)


@many("nanoda104", "R R", {
    "the rule calls the recursor on the same value": lambda t, bs: [app(C("B.rec", "u"), v("m"), v("x"), v("y"), C("B.a")), v("y")],
    "the rules call each other": lambda t, bs: [app(lam("z", app(v("m"), C("B.a")), v("z")), v("x")), v("y")],
    "right rules": (lambda t, bs: [v("x"), v("y")], "A A")})
def _(f, rules):
    two(f, "B", "B.a", "B.b", rules=rules)
    f.define("val", NAT, app(C("B.rec", 1), lam("_", C("B"), NAT), nat(0), nat(1), C("B.a")))
    f.thm("is0", eq(NAT, C("val"), nat(0)), refl(NAT, nat(0)))


@many("nanoda76", "R -", {
    "swapped rules of a proposition": lambda t, bs: [app(lam("h", app(v("m"), C("J.b")), v("h")), v("y")), v("x")],
    "right rules": (lambda t, bs: [v("x"), v("y")], "A -")})
def _(f, rules):
    two(f, "J", "J.a", "J.b", PROP, False, rules)


@case("nanoda76", "rules of a proposition that are swapped and named, 3.2", "- R")
def _(f):
    def change(block, f):
        t, m = C("J"), v("m")
        bs = [("m", pi("t", t, PROP)), ("x", app(m, C("J.a"))), ("y", app(m, C("J.b")))]
        block["recs"][0]["rules"] = [dict(ctor=f.name("J.a"), nfields=0, rhs=f.term(lams(bs, v("y")))),
                                     dict(ctor=f.name("J.b"), nfields=0, rhs=f.term(lams(bs, v("x"))))]
    two(f, "J", "J.a", "J.b", PROP, False, change=change)


# nanoda 83: an ill-typed rule is equal to the right one by proof irrelevance.
@case("nanoda83", "ill-typed rule of a proposition", "R -")
def _(f):
    two(f, "J", "J.a", "J.b", PROP, False, lambda t, bs: [app(C("id", 0), app(v("m"), C("J.a")), INTRO), v("y")])


@case("nanoda83", "rule with a proof of the same statement", "R -")
def _(f):
    two(f, "J", "J.a", "J.b", PROP, False, lambda t, bs: [app(C("id", 0), app(v("m"), C("J.a")), v("x")), v("y")])


# Large elimination that is claimed.
@case("nanoda76", "a proposition with two constructors that eliminates into Type", "R R")
def _(f):
    two(f, "J", "J.a", "J.b", PROP, True)


@case("nanoda76", "the same with the flag set", "- R")
def _(f):
    two(f, "J", "J.a", "J.b", PROP, True, change=lambda bl, f: bl["types"][0].update(hasLargeElim=True))


def exists_like(f, **flags):
    """Ex : Prop | mk : Bool -> Ex, whose field must not come out again."""
    f.ind([("Ex", PROP, [("Ex.mk", arrow(BOOL, C("Ex")))], dict({"isImpredicative": True, "hasProjections": False, "hasEta": False, "isK": False,
                                                                 "hasLargeElim": False}, **flags))])


for label_, flags_, use_ in [
        ("large elimination", {"hasLargeElim": True}, "rec"), ("projections", {"hasProjections": True}, "proj"),
        ("projections, eta, large", {"hasProjections": True, "hasEta": True, "hasLargeElim": True}, "both"),
        ("K, large", {"isK": True, "hasLargeElim": True}, "rec"), ("not impredicative", {"isImpredicative": False}, "proj"),
        ("not impredicative, everything", {"isImpredicative": False, "hasProjections": True, "hasEta": True, "hasLargeElim": True}, "both"),
        ("nothing", {}, "proj"), ("nothing claimed", {}, "rec")]:
    def _(f, flags=flags_, use=use_):
        exists_like(f, **flags)
        E = C("Ex")
        x, y = app(C("Ex.mk"), TT), app(C("Ex.mk"), FF)
        if use in ("rec", "both"):
            get = app(C("Ex.rec", 1), lam("_", E, BOOL), lam("c", BOOL, v("c")))
            f.thm("bad", eq(BOOL, app(get, x), app(get, y)), refl(BOOL, app(get, x)))
        if use in ("proj", "both"):
            f.thm("bad2", eq(BOOL, proj(0, x, "Ex"), proj(0, y, "Ex")), refl(BOOL, proj(0, x, "Ex")))
    case("nanoda76", "a field out of a proof: " + label_, "R R")(_)


# nanoda 79: levels that the record does not declare.
for where_ in ("type", "constructor", "definition", "axiom", "theorem", "opaque"):
    def _(f, w=where_):
        if w == "type":
            f.ind([("U", sort("u"), [("U.a", C("U")), ("U.b", C("U"))])])
            f.define("P", sort("u"), C("U"), ("u",))
            f.thm("pa", app(C("P", 0)), C("U.a"))
        elif w == "constructor":
            f.ind([("U", TYPE, [("U.a", pi("x", app(C("PUnit", "u")), C("U")))])])
        elif w == "definition":
            f.define("P", TYPE, app(C("PUnit", ("succ", 0)) if False else C("PUnit", "u")))
        elif w == "axiom":
            f.axiom("P", sort("u"))
        elif w == "theorem":
            f.thm("P", TRUE, app(lam("_", sort(("succ", "u")), INTRO), sort("u")))
        else:
            f.opaque("P", TRUE, app(lam("_", sort(("succ", "u")), INTRO), sort("u")))
    case("nanoda79", "undeclared level in a " + where_, "R R")(_)


@case("nanoda79", "a level parameter twice", "R R")
def _(f):
    f.define("P", sort(("succ", "u")), sort("u"), ("u", "u"))


@case("nanoda79", "a level parameter twice in a type", "R R")
def _(f):
    f.ind([("U", pi("a", sort("u"), sort(("succ", "u"))), [])], lps=("u", "u"), np=1)


# nanoda 81, 73, 47: quotient constants.
def quot_file(f):
    f.small()


@case("nanoda81", "Quot.lift with its parameters in the other order", "R R", prelude=False)
def _(f):
    f.small()
    f.quot("type"), f.quot("ctor"), f.quot("lift", lps=["v", "u"]), f.quot("ind")


@case("nanoda81", "Quot.lift with another name for a parameter", "R R", prelude=False)
def _(f):
    f.small()
    f.quot("type"), f.quot("ctor"), f.quot("lift", lps=["u", "w"]), f.quot("ind")


@case("nanoda81", "right quotient constants", "A A", prelude=False)
def _(f):
    f.small(), f.quots()


@case("nanoda73", "Quot.ind stated, Quot and Quot.mk are definitions", "R R", prelude=False)
def _(f):
    f.small()
    A = v("A")
    f.ind([("Pair", pi("A", TYPE, TYPE), [("Pair.mk", pi("A", TYPE, arrow(A, A, app(C("Pair"), A))))])], np=1)
    rel = arrow(A, A, PROP)
    # The type of the real Quot.ind, at level 1
    Q = app(C("Quot"), A, v("r"))
    ind_ty = pis([("A", TYPE), ("r", rel), ("M", arrow(Q, PROP)), ("h", pi("x", A, app(v("M"), app(C("Quot.mk"), A, v("r"), v("x"))))),
                  ("q", Q)], app(v("M"), v("q")))
    n = f.name("Quot.ind")
    f.define("Quot", pis([("A", TYPE), ("r", rel)], TYPE), lams([("A", TYPE), ("r", rel)], app(C("Pair"), A)))
    f.define("Quot.mk", pis([("A", TYPE), ("r", rel), ("x", A)], app(C("Quot"), A, v("r"))),
             lams([("A", TYPE), ("r", rel), ("x", A)], app(C("Pair.mk"), A, v("x"), v("x"))))
    f.emit({"quot": dict(kind="ind", levelParams=[], name=n, type=f.term(ind_ty))})
    r = lams([("x", PROP), ("y", PROP)], TRUE)
    P = app(C("Pair"), BOOL)
    M = lam("q", P, arrow(eq(BOOL, proj(0, v("q"), "Pair"), TT), eq(BOOL, proj(1, v("q"), "Pair"), TT)))
    rb = lams([("x", BOOL), ("y", BOOL)], TRUE)
    f.thm("bad", eq(BOOL, FF, TT), app(C("Quot.ind"), BOOL, rb, M, pi("x", BOOL, v("x")) if False else lams(
        [("x", BOOL), ("h", eq(BOOL, v("x"), TT))], v("h")), app(C("Pair.mk"), BOOL, TT, FF), refl(BOOL, TT)))


@case("nanoda73", "Quot.ind stated before the definitions", "R R", prelude=False)
def _(f):
    f.small()
    f.quot("ind")
    rel = arrow(v("A"), v("A"), PROP)
    f.define("Quot", pis([("A", sort("u")), ("r", rel)], sort(("max", 1, "u")) if f.new else sort("u")),
             lams([("A", sort("u")), ("r", rel)], C("PUnit", ("max", 1, "u"))), ("u",))
    f.define("Quot.mk", TYPE, NAT)


# lean4 16734, 15101, 16646, lean4lean 73: a quotient record that says False.
for k_ in ("type", "ctor", "lift", "ind"):
    for n_ in ("goal", None):
        def _(f, k=k_, n=n_):
            f.small()
            f.quots() if n else None
            for q in ("type", "ctor", "lift", "ind"):
                if not n and q != k:
                    f.quot(q)
            f.quot(k, name=n, lps=[], ty=FALSE)
            f.thm("bad", FALSE, C(n or {"type": "Quot", "ctor": "Quot.mk", "lift": "Quot.lift", "ind": "Quot.ind"}[k]))
        case("16734", "quotient record %s : False, kind %s" % (n_ or "in place of the right one", k_), "R R", prelude=False)(_)


@case("16734", "Eq is a type that is always empty, and has a quotient", "R R", prelude=False)
def _(f):
    X = v("X")
    f.ind([("Eq", pis([("X", sort("u")), ("x", X), ("y", X)], PROP), [])], lps=("u",), np=2)
    f.quots()


@case("16734", "Eq with a second constructor", "R R", prelude=False)
def _(f):
    X, x = v("X"), v("x")
    f.ind([("Eq", pis([("X", sort("u")), ("x", X), ("y", X)], PROP),
               [("Eq.refl", pis([("X", sort("u")), ("x", X)], app(C("Eq", "u"), X, x, x))),
                ("Eq.any", pis([("X", sort("u")), ("x", X), ("y", X)], app(C("Eq", "u"), X, x, v("y"))))])], lps=("u",), np=2)
    f.quots()


@case("16734", "Eq is a definition", "R R", prelude=False)
def _(f):
    X = v("X")
    f.ind([("True", PROP, [("True.intro", TRUE)])])
    f.define("Eq", pis([("X", sort("u")), ("x", X), ("y", X)], PROP), lams([("X", sort("u")), ("x", X), ("y", X)], TRUE), ("u",))
    f.define("Eq.refl", pis([("X", sort("u")), ("x", X)], app(C("Eq", "u"), X, v("x"), v("x"))), lams([("X", sort("u")), ("x", X)], INTRO), ("u",))
    f.quots()


# nanoda 101, 100, 97, 95: constructors that do not fit their type.
@case("nanoda101", "Foo.mk : Foo (Foo a) -> Foo a", "R R")
def _(f):
    Foo = C("Foo")
    f.ind([("Foo", arrow(TYPE, TYPE), [("Foo.mk", pi("a", TYPE, arrow(app(Foo, app(Foo, v("a"))), app(Foo, v("a")))))])], np=1)


@case("nanoda101", "Foo.mk : List (Foo (List a)) -> Foo a", "R R")
def _(f):
    Foo, L = C("Foo"), C("List", 0)
    f.ind([("Foo", arrow(TYPE, TYPE), [("Foo.mk", pi("a", TYPE, arrow(app(L, app(Foo, app(L, v("a")))), app(Foo, v("a")))))])], np=1, nested=1)


@case("nanoda101", "the same with the parameter as an index", "R R")
def _(f):
    Foo, L = C("Foo"), C("List", 0)
    f.ind([("Foo", arrow(TYPE, sort(2)), [("Foo.mk", pi("a", TYPE, arrow(app(Foo, app(L, v("a"))), app(Foo, v("a")))))])], np=1)


@case("nanoda100", "U : T -> Type has a constructor in U T.mk", "R R")
def _(f):
    T, U = C("T"), C("U")
    f.ind([("T", TYPE, [("T.mk", T)]), ("U", arrow(T, TYPE), [("U.mk", app(U, C("T.mk")))])])


@case("nanoda100", "U : T -> Type alone, T in the same block", "R R")
def _(f):
    T, U = C("T"), C("U")
    f.ind([("T", TYPE, [("T.mk", T)]), ("U", arrow(T, TYPE), [])])


@case("nanoda100", "the types in the other order", "R R")
def _(f):
    T, U = C("T"), C("U")
    f.ind([("U", arrow(T, TYPE), [("U.mk", app(U, C("T.mk")))]), ("T", TYPE, [("T.mk", T)])])


@many("nanoda97", ". .", {"container with a free constructor name": "mkWrap", "container with the block's name before it": "T.wrap",
                          "container with a _nested name": "_nested.Wrap_1.mk"})
def _(f, mk):
    a, T = v("a"), C("T")
    f.ind([("Wrap", arrow(TYPE, TYPE), [(mk, pi("a", TYPE, arrow(a, app(C("Wrap"), a))))])], np=1)
    f.ind([("T", TYPE, [("T.nil", T), ("T.node", arrow(app(C("Wrap"), T), T))])], nested=1)
    f.define("get", arrow(app(C("Wrap"), BOOL), BOOL), lam("w", app(C("Wrap"), BOOL), proj(0, v("w"), "Wrap")))
    f.thm("right", eq(BOOL, app(C("get"), app(C(mk), BOOL, TT)), TT), refl(BOOL, TT))


@many("nanoda97", "R R", {"wrong value, constructor " + n: n for n in ("mkWrap", "T.wrap", "_nested.Wrap_1.mk", "Wrap.mk")})
def _(f, mk):
    a, T = v("a"), C("T")
    f.ind([("Wrap", arrow(TYPE, TYPE), [(mk, pi("a", TYPE, arrow(a, app(C("Wrap"), a))))])], np=1)
    f.ind([("T", TYPE, [("T.nil", T), ("T.node", arrow(app(C("Wrap"), T), T))])], nested=1)
    f.define("get", arrow(app(C("Wrap"), BOOL), BOOL), lam("w", app(C("Wrap"), BOOL), proj(0, v("w"), "Wrap")))
    f.thm("wrong", eq(BOOL, app(C("get"), app(C(mk), BOOL, TT)), FF), refl(BOOL, FF))


for l_ in (("imax", 0, "u"), ("max", 0, "u"), ("max", "u", "u"), ("imax", "u", "u"), ("max", "u", 0)):
    @case("nanoda95", "a constructor returns Foo.{%s %s %s}" % l_, "R R")
    def _(f, l=l_):
        a = v("a")
        f.ind([("Foo", pi("a", sort("u"), sort(("max", 1, "u"))), [("Foo.mk", pi("a", sort("u"), arrow(a, app(C("Foo", l), a))))])], lps=("u",), np=1)

    @case("nanoda95", "a recursive field Foo.{%s %s %s}" % l_, "R R")
    def _(f, l=l_):
        a = v("a")
        f.ind([("Foo", pi("a", sort("u"), sort(("max", 1, "u"))), [("Foo.mk", pi("a", sort("u"), arrow(a, app(C("Foo", l), a), app(C("Foo", "u"), a))))])],
              lps=("u",), np=1)


@case("nanoda95", "levels in the other order", "R R")
def _(f):
    a, b_ = v("a"), v("b")
    S = sort(("max", 1, ("max", "u", "v")))
    f.ind([("Foo", pis([("a", sort("u")), ("b", sort("v"))], S),
               [("Foo.mk", pis([("a", sort("u")), ("b", sort("v"))], app(C("Foo", "v", "u"), a, b_)))])], lps=("u", "v"), np=2)


# con-leche 6: Sort (max u v) can be Prop.
@case("conleche6", "a pair in Sort (max u v) eliminates into every sort", "R A")
def _(f):
    A, B, l = v("A"), v("B"), ("max", "u", "v")
    bs = [("A", sort("u")), ("B", sort("v"))]
    PP = app(C("PP", "u", "v"), A, B)
    m = v("m")
    rbs = bs + [("m", arrow(PP, sort("u_1"))), ("k", pis([("x", A), ("y", B)], app(m, app(C("PP.mk", "u", "v"), A, B, v("x"), v("y")))))]
    f.ind([("PP", pis(bs, sort(l)), [("PP.mk", pis(bs + [("x", A), ("y", B)], PP))])], lps=("u", "v"), np=2, recs=[
        dict(name="PP.rec", lps=["u_1", "u", "v"], minors=1, type=pis(rbs, pi("t", PP, app(m, v("t")))),
             rules=[("PP.mk", 2, lams(rbs + [("x", A), ("y", B)], app(v("k"), v("x"), v("y"))))])])


# lean4 16681: isReflexive for a field whose arrow is hidden in a definition.
for r_, w_ in ((False, "A -"), (True, "R -")):
    @case("16681", "arrow hidden in a definition, isReflexive %s" % r_, w_)
    def _(f, r=r_):
        T = C("T")
        f.define("Fn", arrow(TYPE, TYPE), lam("a", TYPE, arrow(NAT, v("a"))))
        f.ind([("T", TYPE, [("T.nil", T), ("T.mk", arrow(app(C("Fn"), T), T))], dict(isReflexive=r))])


# lean4 16698: wrong names in `all`, and a large variable.
@many("16698", "R R", {"all has a constructor": ["T", "T.mk"], "all has an unknown name": ["T", "Tx"], "all is empty": [], "all has it twice": ["T", "T"],
                       "all has another type": ["T", "Nat"], "all has only another type": ["Nat"], "all has the recursor": ["T", "T.rec"]})
def _(f, all_):
    def change(block, f):
        block["types"][0]["all"] = [f.name(x) for x in all_]
    f.ind([("T", TYPE, [("T.mk", C("T"))])], change=change)


@case("16698", "all has a constructor; bvar 1048575 unused", "R R")
def _(f):
    def change(block, f):
        block["types"][0]["all"] = [f.name("T"), f.name("T.mk")]
    f.ind([("T", TYPE, [("T.mk", C("T"))])], change=change)
    f.term(b(1048575))


@many("16698", "A A", {"an unused variable %d" % i: i for i in (1048575, 2**20, 2**24, 2**31, 2**32, 2**32 + 1)})
def _(f, i):
    f.term(b(i))
    f.thm("t", TRUE, INTRO)


@many("16698", "R R", {"a loose variable %d" % i: i for i in (1048575, 2**20, 2**24, 2**31, 2**32, 2**32 + 1, 2**64, 2**64 + 1)})
def _(f, i):
    f.define("t", arrow(NAT, NAT), lam("x", NAT, b(i)))


# lean4 16688, 16889, con-leche 7: numbers and names in the records that do not fit.
for key_, val_ in (("cidx", 1), ("numFields", 0), ("numFields", 2), ("numParams", 1), ("induct", "Nat"), ("name", "Nat.succ"), ("levelParams", ["u"]),
                   ("type", "other")):
    @case("16688", "constructor record with another %s (%s)" % (key_, val_), "A A" if key_ == "type" else "R R")
    def _(f, k=key_, x=val_):
        def change(block, f):
            c = block["ctors"][0]
            c[k] = f.name(x) if k in ("induct", "name") else [f.name(y) for y in x] if k == "levelParams" else f.term(arrow(BOOL, C("S"))) if k == "type" else x
        f.ind([("S", TYPE, [("S.mk", arrow(NAT, C("S")))])], change=change)

for key_, val_ in (("numIndices", 1), ("numNested", 1), ("numParams", 1), ("ctors", []), ("ctors", ["S.mk", "S.mk"]), ("ctors", ["S.no"]),
                   ("ctors", ["S.mk", "Nat.succ"]), ("ctors", ["False"]), ("ctors", ["id"]), ("isRec", True), ("levelParams", ["u"]), ("isUnsafe", True)):
    @case("16688", "type record with another %s (%s)" % (key_, val_), "R R")
    def _(f, k=key_, x=val_):
        def change(block, f):
            block["types"][0][k] = [f.name(y) for y in x] if isinstance(x, list) else x
        f.ind([("S", TYPE, [("S.mk", arrow(NAT, C("S")))])], change=change)

for key_, val_ in (("k", True), ("numMinors", 1), ("numMotives", 2), ("numIndices", 1), ("numParams", 1), ("levelParams", []), ("levelParams", ["v"]),
                   ("rules", []), ("rules", "swapped"), ("rules", "first"), ("rules", "fields"), ("name", "B.recx"), ("name", "B.rec_1"), ("isUnsafe", True)):
    @case("16688", "recursor record with another %s (%s)" % (key_, val_), "A A" if key_ == "isUnsafe" else "R R")
    def _(f, k=key_, x=val_):
        def change(block, f):
            r = block["recs"][0]
            if k == "rules":
                if x == "swapped":
                    r[k][0]["rhs"], r[k][1]["rhs"] = r[k][1]["rhs"], r[k][0]["rhs"]
                elif x == "first":
                    r[k] = r[k][:1]
                elif x == "fields":
                    r[k][0]["nfields"] = 1
                else:
                    r[k] = []
            else:
                r[k] = f.name(x) if k == "name" else [f.name(y) for y in x] if isinstance(x, list) else x
        two(f, "B", "B.a", "B.b", change=change)


@case("16688", "recursor rules in the other order", ". .")
def _(f):
    two(f, "B", "B.a", "B.b", change=lambda bl, f: bl["recs"][0]["rules"].reverse())


# ---------------------------------------------------------------------------
# Circles

@case("17530", "a theorem that is its own proof", "R R")
def _(f):
    f.thm("bad", FALSE, C("bad"))


@case("17530", "two theorems that prove each other", "R R")
def _(f):
    f.thm("bad1", FALSE, C("bad2"))
    f.thm("bad2", FALSE, C("bad1"))


@case("17530", "the same with `all` naming both", "R R")
def _(f):
    f.thm("bad1", FALSE, C("bad2"), all=["bad1", "bad2"])
    f.thm("bad2", FALSE, C("bad1"), all=["bad1", "bad2"])


@case("17530", "a definition through a theorem", "R R")
def _(f):
    f.define("d", FALSE, C("t"))
    f.thm("t", FALSE, C("d"))


# N := T -> False and T.mk : N -> T prove False, whatever comes first in the file.
@many("17530", "R R", {"a type whose constructor needs a definition that needs the type: %s" % o: o for o in (
    "T N no bad", "N T no bad", "bad no N T", "no bad T N", "N no bad T")})
def _(f, order):
    N = lam("x", C("T"), app(C("T.rec", 0), lam("_", C("T"), FALSE), lam("n", C("N"), app(v("n"), v("x"))), v("x")))
    say = {
        "T": lambda: f.ind([("T", TYPE, [("T.mk", arrow(C("N"), C("T")))])]),
        "N": lambda: f.define("N", TYPE, arrow(C("T"), FALSE)),
        "no": lambda: f.define("no", C("N"), N),
        "bad": lambda: f.thm("bad", FALSE, app(C("no"), app(C("T.mk"), C("no")))),
    }
    for x in order.split():
        say[x]()


@case("17530", "a type in the type of its own constructor's helper", "R R")
def _(f):
    f.define("P", arrow(TYPE, PROP), lam("a", TYPE, C("Q")))
    f.ind([("T", TYPE, [("T.mk", arrow(app(C("P"), NAT), C("T")))])])
    f.thm("Q", PROP, pi("t", C("T"), FALSE))


@case("17530", "through the recursor of a type", "R R")
def _(f):
    f.define("D", TYPE, app(C("T.rec", 2), lam("_", C("T"), TYPE), NAT, C("T.mk")))
    f.ind([("T", TYPE, [("T.mk", pi("x", C("D"), C("T")))])])


@case("17530", "through a projection", "R R")
def _(f):
    f.define("d", arrow(NAT, NAT), lam("x", NAT, proj(0, app(C("e"), v("x")), "S")))
    f.ind([("S", TYPE, [("S.mk", arrow(NAT, C("S")))])])
    f.define("e", arrow(NAT, C("S")), lam("x", NAT, app(C("S.mk"), app(C("d"), v("x")))))


@case("17530", "a projection's type depends on what uses it", "R R")
def _(f):
    f.define("boom", FALSE, proj(0, C("s"), "S"))
    f.ind([("S", PROP, [("S.mk", arrow(FALSE, C("S")))])])
    f.define("s", C("S"), app(C("S.mk"), C("boom")))


@case("17530", "Nat's own type through a literal", "R R", prelude=False)
def _(f):
    f.ind([("False", PROP, []) ])
    f.ind([("Nat", TYPE, [("Nat.zero", NAT), ("Nat.succ", pi("n", app(lam("_", NAT, NAT), app(C("pick"), nat(3))), NAT))])])
    f.define("pick", arrow(NAT, NAT), lam("x", NAT, nat(5)))


@case("17530", "Nat stated after its literal", "A A", prelude=False)
def _(f):
    f.define("three", NAT, nat(3))
    f.ind([("Nat", TYPE, [("Nat.zero", NAT), ("Nat.succ", arrow(NAT, NAT))])])


@case("17530", "a literal in the block of Nat", ". .", prelude=False)
def _(f):
    f.ind([("Nat", TYPE, [("Nat.zero", NAT), ("Nat.succ", pi("n", app(lam("_", NAT, NAT), nat(3)), NAT))])])


@case("17530", "Nat.add needs a theorem that needs Nat.add", "R R", prelude=False)
def _(f):
    f.small()
    x, y = v("x"), v("y")
    step = lams([("_", NAT), ("r", NAT)], succ(v("r")))
    body = lams([("x", NAT), ("y", NAT)], app(C("Nat.rec", 1), lam("_", NAT, NAT), x, step, y))
    f.define("Nat.add", arrow(NAT, NAT, NAT), app(lam("_", eq(NAT, op("add", nat(2), nat(2)), nat(4)), body), C("t")))
    f.thm("t", eq(NAT, op("add", nat(2), nat(2)), nat(4)), refl(NAT, nat(4)))


# ---------------------------------------------------------------------------
# Unsafe and partial constants (17054, comparator 66)

for how_ in ("partial", "unsafe"):
    for use_ in ("nothing", "a theorem", "a definition", "a type", "a constructor", "an axiom", "an unused argument", "a projection", "reduction"):
        def _(f, how=how_, use=use_):
            f.define("p", FALSE, C("p") if how == "partial" else b(999), safety=how)
            f.define("two", NAT, nat(2), safety=how)
            if use == "a theorem":
                f.thm("bad", FALSE, C("p"))
            elif use == "a definition":
                f.define("bad", FALSE, C("p"))
            elif use == "a type":
                f.ind([("T", app(lam("_", FALSE, TYPE), C("p")), [])])
            elif use == "a constructor":
                f.ind([("T", TYPE, [("T.mk", arrow(app(lam("_", FALSE, NAT), C("p")), C("T")))])])
            elif use == "an axiom":
                f.axiom("bad", app(lam("_", FALSE, TRUE), C("p")))
            elif use == "an unused argument":
                f.thm("bad", TRUE, app(lam("_", FALSE, INTRO), C("p")))
            elif use == "a projection":
                f.define("s", app(C("And"), TRUE, FALSE), C("s"), safety=how)
                f.thm("bad", FALSE, proj(1, C("s"), "And"))
            elif use == "reduction":
                f.thm("bad", eq(NAT, C("two"), nat(2)), refl(NAT, nat(2)))
        case("17054", "%s constant used by %s" % (how_, use_), "A A" if use_ == "nothing" else "R R")(_)


@case("17054", "unsafe type with a negative field, used by a theorem", "R R")
def _(f):
    T = C("T")
    f.ind([("T", TYPE, [("T.mk", arrow(arrow(T, FALSE), T))])], rec=True,
          change=lambda bl, f: [x.update(isUnsafe=True) for k in ("types", "ctors", "recs") for x in bl[k]])
    no = lam("x", T, app(C("T.rec", 0), lam("_", T, FALSE), lam("n", arrow(T, FALSE), app(v("n"), v("x"))), v("x")))
    f.thm("bad", FALSE, app(no, app(C("T.mk"), no)))


@case("17054", "unsafe type, its constructor safe", "R R")
def _(f):
    T = C("T")
    f.ind([("T", TYPE, [("T.mk", arrow(arrow(T, FALSE), T))])], rec=True, change=lambda bl, f: bl["types"][0].update(isUnsafe=True))


@case("17054", "unsafe axiom False, used", "R R")
def _(f):
    f.axiom("a", FALSE, unsafe=True)
    f.thm("bad", FALSE, C("a"))


@case("17054", "unsafe opaque constant, used", "R R")
def _(f):
    f.opaque("a", FALSE, C("a"), unsafe=True)
    f.thm("bad", FALSE, C("a"))


# ---------------------------------------------------------------------------
# The text of the file

def with_line(f, make, at=None):
    lines = f.rows
    x = make(f)
    lines.insert(len(lines) if at is None else at, x)
    return "\n".join(lines) + "\n"


def bad_thm(f, name="bad", good=False):
    n = f.name(name)
    return dict(all=[n], levelParams=[], name=n, type=f.term(TRUE if good else FALSE), value=f.term(INTRO))


def dump(x): return json.dumps(x, separators=(",", ":"))


@case("16876", "an ill-typed theorem on line 1 in place of the header", "R R")
def _(f):
    f.rows[0] = dump({"thm": bad_thm(f)})


@case("16876", "an ill-typed theorem in the header's row", "R R")
def _(f):
    head = json.loads(f.rows[0])
    head["thm"] = bad_thm(f)
    f.rows[0] = dump(head)


@case("16876", "no header", ". .")
def _(f):
    del f.rows[0]


@case("16876", "an ill-typed theorem before the header", "R R")
def _(f):
    f.rows.insert(0, dump({"thm": bad_thm(f)}))


@case("16876", "a second header in the middle, of the other format", "R R")
def _(f):
    f.rows.append(dump({"meta": {"format": {"version": "3.1.0" if f.new else "3.2.0"}}}))


GOOD, BAD = "good", "bad"
for label_, form_ in {
        "a row with def and thm, thm is wrong": lambda f: '{"def":%s,"thm":%s}' % (dump(dict(bad_thm(f, "g", True), hints="abbrev", safety="safe")), dump(bad_thm(f))),
        "a row with thm and def, thm is wrong": lambda f: '{"thm":%s,"def":%s}' % (dump(bad_thm(f)), dump(dict(bad_thm(f, "g", True), hints="abbrev", safety="safe"))),
        "a row with thm twice, the first wrong": lambda f: '{"thm":%s,"thm":%s}' % (dump(bad_thm(f)), dump(bad_thm(f, "g", True))),
        "a row with thm twice, the second wrong": lambda f: '{"thm":%s,"thm":%s}' % (dump(bad_thm(f, "g", True)), dump(bad_thm(f))),
        "a name and a wrong thm in one row": lambda f: '{"in":%d,"str":{"pre":0,"str":"zz"},"thm":%s}' % (f.nn, dump(bad_thm(f))),
        "a term and a wrong thm in one row": lambda f: '{"ie":%d,"sort":0,"thm":%s}' % (f.ne, dump(bad_thm(f))),
        "two rows on one line, the second wrong": lambda f: '{"thm":%s}{"thm":%s}' % (dump(bad_thm(f, "g", True)), dump(bad_thm(f))),
        "two rows on one line with a space": lambda f: '{"thm":%s} {"thm":%s}' % (dump(bad_thm(f, "g", True)), dump(bad_thm(f))),
        "two rows on one line with a carriage return": lambda f: '{"thm":%s}\r{"thm":%s}' % (dump(bad_thm(f, "g", True)), dump(bad_thm(f))),
        "a comma after the row": lambda f: '{"thm":%s},' % dump(bad_thm(f)),
        "a wrong thm after a blank line": lambda f: '\n\n{"thm":%s}' % dump(bad_thm(f)),
        "a wrong thm after a line of blanks": lambda f: '   \n \t \n{"thm":%s}' % dump(bad_thm(f)),
        "a wrong thm after a zero byte": lambda f: '\0\n{"thm":%s}' % dump(bad_thm(f)),
        "a wrong thm after a line with only a bracket": lambda f: '[\n{"thm":%s}' % dump(bad_thm(f)),
        "a wrong thm in an array": lambda f: '[{"thm":%s}]' % dump(bad_thm(f)),
        "a wrong thm under an unknown key": lambda f: '{"theorem":%s}' % dump(bad_thm(f)),
        "a wrong thm with an escaped key": lambda f: '{"\\u0074hm":%s}' % dump(bad_thm(f)),
        "a wrong thm with blanks": lambda f: ' { "thm" : %s } ' % json.dumps(bad_thm(f)),
        "type twice, the first right": lambda f: '{"thm":{"all":[%(name)d],"levelParams":[],"name":%(name)d,"type":%(t)d,"type":%(type)d,"value":%(value)d}}' % dict(bad_thm(f), t=f.term(TRUE)),
        "type twice, the second right": lambda f: '{"thm":{"all":[%(name)d],"levelParams":[],"name":%(name)d,"type":%(type)d,"type":%(t)d,"value":%(value)d}}' % dict(bad_thm(f), t=f.term(TRUE)),
        "value left out": lambda f: '{"thm":{"all":[%(name)d],"levelParams":[],"name":%(name)d,"type":%(type)d}}' % bad_thm(f),
        "value null": lambda f: '{"thm":{"all":[%(name)d],"levelParams":[],"name":%(name)d,"type":%(type)d,"value":null}}' % bad_thm(f),
        "type is a term of a later row": lambda f: '{"thm":{"all":[%d],"levelParams":[],"name":%d,"type":%d,"value":%d}}\n{"ie":%d,"sort":0}' % (
            f.name("bad"), f.name("bad"), f.ne + 1, f.term(INTRO), f.ne + 1),
        "name row used by two ids": lambda f: '{"in":%d,"str":{"pre":%d,"str":"intro"}}\n{"thm":%s}' % (f.nn, f.name("False"), dump(bad_thm(f)))}.items():
    case("nanoda96", label_, "R R")(lambda f, make=form_: with_line(f, make))


@case("lean4export64", "a term id bound again", "R R")
def _(f):
    # value is `True.intro : True`; then the id of its type is bound to False
    t, i = f.term(TRUE), f.term(INTRO)
    f.emit({"ie": f.ne, "const": {"name": f.name("True"), "us": []}})
    n, ty = f.name("bad"), f.ne
    f.emit({"thm": dict(all=[n], levelParams=[], name=n, type=ty, value=i)})
    f.emit({"ie": ty, "const": {"name": f.name("False"), "us": []}})
    f.ne += 1
    f.emit({"thm": dict(all=[f.name("boom")], levelParams=[], name=f.name("boom"), type=ty, value=f.term(C("bad")))})


@case("lean4export64", "a name id bound again", "R R")
def _(f):
    n = f.name("fresh")
    f.emit({"in": n, "str": {"pre": 0, "str": "False"}})
    f.thm("bad", C("fresh"), INTRO)


@case("lean4export64", "a level id bound again", "R R")
def _(f):
    l = f.level(7)
    f.emit({"il": l, "succ": 0})
    f.define("t", sort(7), PROP)


@case("lean4export64", "the same theorem name twice, the second wrong", "R R")
def _(f):
    f.thm("t", TRUE, INTRO)
    f.thm("t", FALSE, INTRO)


@case("lean4export64", "a constant stated again as something else", "R R")
def _(f):
    f.define("True", TYPE, PROP)


@case("16877", "two lone surrogates are equal", "R R")
def _(f):
    # json.dumps writes them as \ud800 and \ud801
    f.thm("bad", eq(STRING, s("\ud800"), s("\ud801")), refl(STRING, s("\ud800")))


for label_, one_, two_, want_ in [
        ("a pair of escapes and the letter itself", '"\\ud83d\\ude00"', '"\U0001F600"', "A A"),
        ("two low surrogates", '"\\udc00"', '"\\udc01"', "R R"), ("a high one before a letter", '"\\ud800a"', '"\\ud801a"', "R R"),
        ("a lone surrogate and the replacement", '"\\ud800"', '"\\ufffd"', "R R"),
        ("a zero in the text", '"a\\u0000b"', '"a\\u0000c"', "R R"), ("a zero in the text, the same", '"a\\u0000b"', '"a\\u0000b"', "A A"),
        ("capital hexadecimal digits", '"\\u00E9"', '"\\u00e9"', "A A"), ("composed and decomposed", '"\\u00e9"', '"e\\u0301"', "R R"),
        ("all short escapes", '"\\b\\f\\n\\r\\t\\/\\\\\\""', '"\\u0008\\u000c\\u000a\\u000d\\u0009/\\u005c\\u0022"', "A A"),
        ("an unknown escape", '"\\x41"', '"A"', "R R"), ("a raw line feed is no text", '"\t"', '"\\t"', ". ."),
        ("the empty text", '""', '""', "A A"), ("the empty text and a zero", '""', '"\\u0000"', "R R")]:
    def _(f, one=one_, two_=two_):
        x, y = f.ne, f.ne + 1
        f.rows += ['{"ie":%d,"strVal":%s}' % (x, one), '{"ie":%d,"strVal":%s}' % (y, two_)]
        f.ne += 2
        f.thm("t", eq(STRING, ("ie", x), ("ie", y)), refl(STRING, ("ie", x)))
    case("16877", label_, want_)(_)


for label_, bytes_ in {"an overlong form": b"\xc0\x80", "a cut letter": b"\xe2\x82", "a surrogate as bytes": b"\xed\xa0\x80", "a byte ff": b"\xff",
                       "beyond the last letter": b"\xf4\x90\x80\x80", "a stray tail byte": b"\x80"}.items():
    for where_ in ("text", "name"):
        def _(f, raw=bytes_, where=where_):
            if where == "text":
                x, y = f.ne, f.ne + 1
                f.rows += ['{"ie":%d,"strVal":"@@"}' % x, '{"ie":%d,"strVal":"a"}' % y]
                f.ne += 2
                f.thm("t", eq(STRING, ("ie", x), ("ie", x)), refl(STRING, ("ie", x)))
            else:
                f.rows.append('{"in":%d,"str":{"pre":0,"str":"@@"}}' % f.nn)
                f.names[("@@",)] = f.nn
                f.nn += 1
                f.thm("@@", TRUE, INTRO)
            return f.text().encode().replace(b"@@", raw)
        case("16877", "bytes that are no UTF-8 in a %s: %s" % (where_, label_), "R R")(_)


@many("16877", "R R", {"number " + repr(n): (n, "A R" if n == "1_0" else "R R") for n in ("1_0", "+10", " 10", "10 ", "0x0a", "1e1", "10.0", "-10", "", "\u0661\u0660")})
def _(f, n):
    x = f.ne
    f.rows.append('{"ie":%d,"natVal":%s}' % (x, json.dumps(n)))
    f.ne += 1
    f.thm("t", eq(NAT, ("ie", x), nat(10)), refl(NAT, nat(10)))


@many("16877", ". .", {"number 010": "010", "number 00": "00", "number without quotes": 10})
def _(f, n):
    x = f.ne
    f.rows.append('{"ie":%d,"natVal":%s}' % (x, json.dumps(n)))
    f.ne += 1
    f.thm("t", eq(NAT, ("ie", x), nat(int(n))), refl(NAT, nat(int(n))))


@many("16877", "R R", {"number %r is another one" % n: (n, m) for n, m in (("010", 8), ("1_0", 1), ("00", 1), ("9" * 40, 10**40))})
def _(f, x):
    i = f.ne
    f.rows.append('{"ie":%d,"natVal":%s}' % (i, json.dumps(x[0])))
    f.ne += 1
    f.thm("t", eq(NAT, ("ie", i), nat(x[1])), refl(NAT, nat(x[1])))


# lean4 10475: the type of a let that needs an earlier let.
@case("10475", "let y := Prop; let x : y := True; p x", "A A")
def _(f):
    p = v("p")
    P = pi("a", PROP, v("a"))
    lhs = let("y", TYPE, PROP, let("x", v("y"), TRUE, app(p, v("x"))))
    f.thm("t", pi("p", P, eq(TRUE, lhs, app(p, TRUE), 0)), lam("p", P, refl(TRUE, app(p, TRUE), 0)))


@case("10475", "the same with a wrong value", "R R")
def _(f):
    p = v("p")
    P = pi("a", PROP, v("a"))
    lhs = let("y", TYPE, PROP, let("x", v("y"), NAT, app(p, v("x"))))
    f.thm("t", pi("p", P, eq(TRUE, lhs, app(p, TRUE), 0)), lam("p", P, refl(TRUE, app(p, TRUE), 0)))


# lean4 16735, 16738: a constant with the name of an auxiliary recursor.
for n_, w_ in {"T.rec_1": "R R", "T.rec_2": "A A", "T.rec": "R R", "T.below": "A A"}.items():
    for late_ in (False, True):
        def _(f, n=n_, late=late_):
            T = C("T")
            if not late:
                f.thm(n, TRUE, INTRO)
            f.ind([("T", TYPE, [("T.mk", arrow(app(C("List", 0), T), T))])], nested=1)
            if late:
                f.thm(n, TRUE, INTRO)
        case("16735", "a theorem %s %s a nested T" % (n_, "after" if late_ else "before"), w_)(_)
# ---------------------------------------------------------------------------
# Crashes and endless runs

def regular(n): return {"regular": n}


def nat_rec(l, motive, z, s_, n): return app(C("Nat.rec", l), motive, z, s_, n)
def bool_rec(l, t, no, yes, x): return app(C("Bool.rec", l), lam("_", BOOL, t), no, yes, x)


@many("16973", "a a", {"fuel %d" % n: n for n in (2, 4, 8)})
def _(f, fuel):
    Opt, SS, flag, n = C("Opt"), C("Rec2"), v("flag"), v("n")
    f.ind([("Opt", TYPE, [("Opt.no", Opt), ("Opt.so", arrow(NAT, Opt))])])
    f.ind([("Rec2", TYPE, [("Rec2.mk", arrow(NAT, arrow(NAT, NAT), SS))])])
    opt = lambda l, t, no, so, x: app(C("Opt.rec", l), lam("_", Opt, t), no, so, x)
    f.define("myBind", arrow(Opt, arrow(NAT, Opt), Opt), lams([("x", Opt), ("g", arrow(NAT, Opt))], opt(1, Opt, C("Opt.no"), lam(
        "a", NAT, app(v("g"), v("a"))), v("x"))), hints=regular(1))
    so = lambda x: app(C("Opt.so"), x)
    bind = lambda x, name, body: app(C("myBind"), x, lam(name, NAT, body))
    same = lambda x, k: app(C("Nat.beq"), x, nat(k))
    f.define("stepBody", arrow(BOOL, Opt, Opt, Opt), lams([("flag", BOOL), ("k1", Opt), ("k2", Opt)], bind(
        bool_rec(1, Opt, so(nat(2)), so(nat(1)), flag), "v1", bind(bool_rec(1, Opt, so(nat(4)), so(nat(3)), same(v("v1"), 1)), "v2", bind(
            bool_rec(1, Opt, v("k2"), v("k1"), same(v("v2"), 3)), "v3", bind(bool_rec(1, Opt, v("k2"), v("k1"), same(v("v3"), 0)), "v4", so(v("v4"))))))),
             hints=regular(5))
    f.define("recVisit", arrow(BOOL, NAT, Opt), lams([("flag", BOOL), ("n", NAT)], nat_rec(1, lam("_", NAT, Opt), C("Opt.no"), lams(
        [("m", NAT), ("r", Opt)], app(C("stepBody"), flag, v("r"), v("r"))), n)), hints=regular(6))
    PS = app(C("PProd", 1, 1), SS, C("Unit"))
    f.define("mkPair", arrow(BOOL, NAT, PS), lams([("flag", BOOL), ("n", NAT)], app(C("PProd.mk", 1, 1), SS, C("Unit"), app(
        C("Rec2.mk"), nat(0), lam("_", NAT, opt(1, NAT, nat(0), lam("k", NAT, v("k")), app(C("recVisit"), flag, n)))), C("Unit.unit"))), hints=regular(7))
    f.define("getS", arrow(BOOL, NAT, SS), lams([("flag", BOOL), ("n", NAT)], proj(0, app(C("mkPair"), flag, n), "PProd")), hints=regular(8))
    l = lambda k: proj(0, app(C("getS"), flag, k), "Rec2")
    bs = [("flag", BOOL), ("d", NAT)]
    f.thm("mre", pis(bs, eq(NAT, l(op("add", v("d"), nat(fuel))), l(nat(fuel)))), lams(bs, refl(NAT, l(nat(fuel)))))


# The last one gets 16 million levels deep.
@many("16891", "a a", {"%d definitions, each %d levels up" % x: (x, w) for x, w in (((16, 64), "a a"), ((256, 256), "a a"), ((1024, 1024), "a a"), ((4097, 4096), "t t"))})
def _(f, x):
    n, up = x
    l = f.level("u")
    for _ in range(up):
        f.emit({"il": f.nl, "succ": l})
        l = f.nl
        f.nl += 1
    f.emit({"il": f.nl, "succ": l})
    l1 = f.nl
    f.nl += 1
    poly = pi("P", PROP, arrow(v("P"), v("P")))
    s0, s1 = f.row("sort", l), f.row("sort", l1)
    u = f.name("u")
    prop = f.term(PROP)

    def d(i, value):
        k = f.name("d_%d" % i)
        f.emit({"def": dict(all=[k], hints=regular(i + 1), levelParams=[u], name=k, safety="safe", type=prop, value=value)})
        return k
    k = d(0, f.term(app(lam("x", ("ie", s1), poly), ("ie", s0))))
    for i in range(1, n):
        k = d(i, f.row("const", {"name": k, "us": [l]}))
    t = f.row("const", {"name": k, "us": [0]})
    f.thm("trigger", ("ie", t), lams([("P", PROP), ("p", v("P"))], v("p")))


def walk_file(f, n, slow):
    x, m, w = v("x"), v("m"), v("w")
    two = lambda k: op("mul", nat(2), k)
    f.define("walk", arrow(NAT, NAT, BOOL), lam("n", NAT, app(C("Nat.rec", 1), lam("_", NAT, arrow(NAT, BOOL)), lam("x", NAT, TT), lams(
        [("m", NAT), ("w", arrow(NAT, BOOL)), ("x", NAT)], app(C("Bool.and"), app(w, two(x)), app(w, op("add", two(x), nat(1))))), v("n"))), hints=regular(3))
    f.axiom("walk_eq", pis([("n", NAT), ("x", NAT)], eq(BOOL, app(C("walk"), v("n"), x), TT)))
    F = arrow(BOOL, TYPE)
    bs = [("a", BOOL), ("b", BOOL), ("h", eq(BOOL, v("a"), v("b"))), ("F", F), ("v", app(v("F"), v("a")))]
    f.define("transport", pis(bs, app(v("F"), v("b"))), lams(bs, app(C("Eq.rec", 1, 1), BOOL, v("a"), lams(
        [("c", BOOL), ("_", eq(BOOL, v("a"), v("c")))], app(v("F"), v("c"))), v("v"), v("b"), v("h"))), hints=regular(1))
    W = app(C("walk"), nat(n), nat(1))
    tr = app(C("transport"), W, TT, app(C("walk_eq"), nat(n), nat(1)), v("F"))
    bs = [("F", F), ("v", app(v("F"), W))]
    f.define("comp", pis([("A", TYPE), ("B", TYPE), ("g", arrow(v("A"), v("B"))), ("k", arrow(v("A"), v("A"))), ("x", v("A"))], v("B")),
             lams([("A", TYPE), ("B", TYPE), ("g", arrow(v("A"), v("B"))), ("k", arrow(v("A"), v("A"))), ("x", v("A"))], app(v("g"), app(v("k"), x))),
             hints=regular(1))
    wrapped = app(C("comp"), app(v("F"), W), app(v("F"), TT), tr, app(C("id", 1), app(v("F"), W)), v("v")) if slow else app(tr, v("v"))
    f.thm("repro", pis(bs, eq(app(v("F"), TT), app(tr, v("v")), app(tr, v("v")))), lams(bs, refl(app(v("F"), TT), wrapped)))


for n_ in (4, 10, 14):
    for slow_ in (False, True):
        case("17213", "transport over walk %d%s" % (n_, ", one side composed with id" if slow_ else ""), "a a")(lambda f, n=n_, k=slow_: walk_file(f, n, k))


@many("16088", "a a", {"%d doublings of a projection" % n: n for n in (4, 12, 24, 60)})
def _(f, n):
    F = arrow(NAT, NAT)
    P = app(C("PProd", 1, 1), F, NAT)
    pair = lambda g: app(C("PProd.mk", 1, 1), F, NAT, g, nat(0))
    first = lambda p: proj(0, p, "PProd")
    step = lams([("k", NAT), ("p", P)], pair(lam("x", NAT, app(first(v("p")), app(first(v("p")), v("x"))))))
    f.define("iterator", arrow(NAT, P), lam("n", NAT, nat_rec(1, lam("_", NAT, P), pair(lam("x", NAT, v("x"))), step, v("n"))), hints=regular(1))
    l, r = (app(first(app(C("iterator"), k)), v("x")) for k in (nat(n), op("add", nat(n), nat(0))))
    f.thm("t", pi("x", NAT, eq(NAT, l, r)), lam("x", NAT, refl(NAT, l)))
    # and with a type that depends on it, as in the report
    Fin = lambda a: app(C("Fin"), succ(a))
    f.define("castFin", pis([("x", NAT), ("i", Fin(l))], Fin(r)), lams([("x", NAT), ("i", Fin(l))], v("i")))


@many("17552", "a a", {"%d steps" % n: n for n in (100, 2000, 20000, 1000000)})
def _(f, n):
    x = v("x")
    f.ind([("Box", TYPE, [("Box.mk", arrow(arrow(NAT, NAT), C("Box")))])])
    f.define("heavy", arrow(NAT, NAT), lam("x", NAT, nat_rec(1, lam("_", NAT, NAT), x, lams([("_", NAT), ("r", NAT)], v("r")), nat(n))), hints=regular(2))
    f.define("box", C("Box"), app(C("Box.mk"), C("heavy")), hints=regular(3))
    f.define("via", arrow(C("Box"), NAT, NAT), lams([("b", C("Box")), ("x", NAT)], app(proj(0, v("b"), "Box"), x)), hints=regular(1))
    f.thm("t", pi("x", NAT, eq(NAT, app(C("heavy"), x), app(C("via"), C("box"), x))), lam("x", NAT, refl(NAT, app(C("heavy"), x))))


for k_ in (10, 1000, 100000):
    def _(f, k=k_, good=True):
        P = app(C("PProd.mk", 1, 1), NAT, NAT, nat(5), v("r"))
        t = op("add", proj(0, P, "PProd"), nat(k))
        f.thm("t", pi("r", NAT, eq(NAT, t, nat(k + 5 if good else k + 6))), lam("r", NAT, refl(NAT, nat(k + 5 if good else k + 6))))
    case("nanoda77", "(5, r).1 + %d = %d" % (k_, k_ + 5), "a a")(_)
    case("nanoda77", "(5, r).1 + %d = %d" % (k_, k_ + 6), "R R")(lambda f, g=_: g(f, good=False))


@many("nanoda77", "R R", {"x + %d = x" % k: k for k in (1, 100000)})
def _(f, k):
    f.thm("t", pi("x", NAT, eq(NAT, op("add", v("x"), nat(k)), v("x"))), lam("x", NAT, refl(NAT, v("x"))))


@many("nanoda77", "a a", {"x + %d = succ (x + %d)" % (k, k - 1): k for k in (2, 100000)})
def _(f, k):
    f.thm("t", pi("x", NAT, eq(NAT, op("add", v("x"), nat(k)), succ(op("add", v("x"), nat(k - 1))))), lam("x", NAT, refl(NAT, op("add", v("x"), nat(k)))))


for n_ in (2**32 - 1, 2**32, 2**63, 2**64 - 1, 2**64, 2**70):
    for key_ in ("numFields", "numParams", "cidx"):
        @case("conron4", "constructor with %s %d" % (key_, n_), "R R")
        def _(f, n=n_, k=key_):
            f.ind([("T", TYPE, [("T.mk", C("T"))])], change=lambda bl, f: bl["ctors"][0].update({k: n}))
    for key_ in ("numParams", "numIndices", "numNested"):
        @case("conron4", "type with %s %d" % (key_, n_), "R R")
        def _(f, n=n_, k=key_):
            f.ind([("T", TYPE, [("T.mk", C("T"))])], change=lambda bl, f: bl["types"][0].update({k: n}))
    for key_ in ("numParams", "numIndices", "numMinors", "numMotives", "nfields"):
        @case("conron4", "recursor with %s %d" % (key_, n_), "R R")
        def _(f, n=n_, k=key_):
            two(f, "B", "B.a", "B.b", change=lambda bl, f: (bl["recs"][0] if k != "nfields" else bl["recs"][0]["rules"][0]).update({k: n}))

    @case("conron4", "definition with height %d" % n_, ". .")
    def _(f, n=n_):
        f.define("t", NAT, nat(3), hints=regular(n))


# lean4 16230: 2 ^ 16777217 has more digits than a word can count bits.
# Lean refuses as well: it does not evaluate what might take more than 128 MB.
@many("16230", ". .", {"2^%d %% 2 = 0" % n: n for n in (2**24 - 1, 2**24 + 1, 2**26)})
def _(f, n):
    f.thm("t", eq(NAT, op("mod", op("pow", nat(2), nat(n)), nat(2)), nat(0)), refl(NAT, nat(0)))


@many("16230", "R R", {"2^%d %% 2 = 1" % n: n for n in (2**24 + 1, 2**32, 2**40, 2**64, 2**64 + 1)})
def _(f, n):
    f.thm("t", eq(NAT, op("mod", op("pow", nat(2), nat(n)), nat(2)), nat(1)), refl(NAT, nat(1)))


@many("16230", ". .", {"1 ^ 2^70": ("pow", 1, 2**70, 1), "0 ^ 2^70": ("pow", 0, 2**70, 0), "0 <<< 2^70": ("shiftLeft", 0, 2**70, 0), "2 ^ 2^40 = 0": ("pow", 2, 2**40, 0)})
def _(f, x):
    not_equal(f, NAT, op(x[0], nat(x[1]), nat(x[2])), nat(x[3]), refl(NAT, nat(x[3])))


# Deep terms
for depth_ in (1000, 100000):
    @case("5775", "Nat.succ %d times, against the number" % depth_, "a a")
    def _(f, n=depth_):
        t = f.term(C("Nat.zero"))
        sc = f.term(C("Nat.succ"))
        for _ in range(n):
            f.emit({"app": {"arg": t, "fn": sc}, "ie": f.ne})
            t = f.ne
            f.ne += 1
        f.thm("t", eq(NAT, ("ie", t), nat(n)), refl(NAT, nat(n)))

    @case("5775", "Nat.succ %d times, against one more" % depth_, "R R")
    def _(f, n=depth_):
        t = f.term(C("Nat.zero"))
        sc = f.term(C("Nat.succ"))
        for _ in range(n):
            f.emit({"app": {"arg": t, "fn": sc}, "ie": f.ne})
            t = f.ne
            f.ne += 1
        f.thm("t", eq(NAT, ("ie", t), nat(n + 1)), refl(NAT, nat(n + 1)))


# ---------------------------------------------------------------------------
# Files that are right, and that some checker refuses

def bar(f, args, nested):
    B = C("Bar")
    f.ind([("Foo", arrow(TYPE, TYPE), [("Foo.mk", pi("a", TYPE, arrow(v("a"), app(C("Foo"), v("a")))))])], np=1)
    f.ind([("Bar", TYPE, [("Bar.c%d" % i, arrow(app(C("Foo"), x), B)) for i, x in enumerate(args)])], nested=nested, rec=True)


# As Lean: every spelling of the parameter gets its own motive.
for label_, args_, nested_, want_ in [
        ("Foo Bar and Foo (id Bar), 2 nested", [C("Bar"), app(C("id", 2), TYPE, C("Bar"))], 2, "A A"),
        ("Foo Bar and Foo (id Bar), 1 nested", [C("Bar"), app(C("id", 2), TYPE, C("Bar"))], 1, "R R"),
        ("Foo (id Bar) alone", [app(C("id", 2), TYPE, C("Bar"))], 1, ". ."), ("Foo (id Bar) and Foo Bar", [app(C("id", 2), TYPE, C("Bar")), C("Bar")], 2, "A A"),
        ("Foo Bar twice, 1 nested", [C("Bar"), C("Bar")], 1, "A A"), ("Foo Bar twice, 2 nested", [C("Bar"), C("Bar")], 2, "R R")]:
    case("5775", label_, want_)(lambda f, a=args_, n=nested_: bar(f, a, n))


def spelled(f, one, two_, nested, wrap=None):
    L, B = C("List", 0), C("Nest")
    f.ind([("Nest", TYPE, [("Nest.a", arrow(app(L, one), B)), ("Nest.b", arrow(app(L, two_), B))], dict(isReflexive=one[0] == "forallE"))],
          nested=nested, rec=True)


NEST = C("Nest")
for label_, one_, two_ in [
        ("binder info", pi("x", NAT, NEST), pi("x", NAT, NEST, "implicit")), ("binder names", pi("x", NAT, NEST), pi("y", NAT, NEST)),
        ("instance and strict binders", pi("x", NAT, NEST, "instImplicit"), pi("x", NAT, NEST, "strictImplicit")),
        ("let and have", let("x", NAT, nat(0), NEST), let("x", NAT, nat(0), NEST, True)), ("mdata", md(NEST), NEST), ("mdata, the other order", NEST, md(NEST)),
        ("the names of a let", let("x", NAT, nat(0), NEST), let("y", NAT, nat(0), NEST))]:
    for n_ in (1, 2):
        # Lean decides which of the two numbers is right; the table shows its verdict.
        case("17268", "occurrences that differ in %s, %d nested" % (label_, n_), ". .")(lambda f, a=one_, b_=two_, n=n_: spelled(f, a, b_, n))


# lean4 17409: a proposition nested in one that is K-like.
@many("17409", ". .", {"KBox T": True, "KBox T, T in Type": False})
def _(f, in_prop):
    p, T = v("p"), C("T")
    if in_prop:
        f.ind([("KBox", arrow(PROP, PROP), [("KBox.mk", pi("p", PROP, app(C("KBox"), p)))])], np=1)
        f.ind([("T", PROP, [("T.mk", arrow(app(C("KBox"), T), T))], dict(isImpredicative=False, isK=False, hasLargeElim=False))], nested=1)
    else:
        f.ind([("KBox", arrow(TYPE, PROP), [("KBox.mk", pi("p", TYPE, app(C("KBox"), p)))])], np=1)
        f.ind([("T", TYPE, [("T.nil", T), ("T.mk", arrow(app(C("KBox"), T), T))])], nested=1)


# lean4 16242: the field is in a sort that fits, but the levels are compared in a simple way.
@many("16242", ". .", {"x : Sort (imax (u+1) u)": ("imax", ("succ", "u"), "u"), "x : Sort (u+1)": (("succ", "u"), "A A")})
def _(f, l):
    J = C("J", "u")
    f.ind([("J", sort(("succ", ("succ", "u"))), [("J.mk", arrow(sort(l), J))])], lps=("u",))


# lean4 16133, 15529: only a later type of the block names a constant.
@case("16133", "A : Prop, AB : Bool -> Prop", "A A")
def _(f):
    f.ind([("A", PROP, [("A.mk", C("A"))], dict(hasProjections=False, hasEta=False)), ("AB", arrow(BOOL, PROP), [])])


@case("16133", "the constant is stated after the block", "A A")
def _(f):
    f.ind([("A", PROP, [("A.mk", C("A"))], dict(hasProjections=False, hasEta=False)), ("AB", arrow(C("late"), PROP), [])])
    f.define("late", TYPE, NAT)


@case("16133", "A0 : optParam Nat c0 -> Prop and B0", "A A")
def _(f):
    f.define("optParam", pis([("a", sort("u")), ("d", v("a"))], sort("u")), lams([("a", sort("u")), ("d", v("a"))], v("a")), ("u",))
    f.define("c0", NAT, nat(0))
    A0, B0 = C("A0"), C("B0")
    f.ind([("A0", arrow(app(C("optParam", 1), NAT, C("c0")), PROP), [("A0.mk", pi("n", NAT, arrow(B0, app(A0, v("n")))))], dict(isImpredicative=True)),
           ("B0", PROP, [("B0.mk", pi("n", NAT, arrow(app(A0, v("n")), B0)))], dict(isImpredicative=True))])


# nanoda 102: a projection out of a type with an index: right for 4.37, not for 4.38.
@case("nanoda102", "Idx.get", "A R")
def _(f):
    I = C("Idx")
    f.ind([("Idx", arrow(NAT, TYPE), [("Idx.mk", pis([("v", NAT), ("n", NAT)], app(I, v("n"))))])])
    f.define("Idx.get", pis([("n", NAT), ("t", app(I, v("n")))], NAT), lams([("n", NAT), ("t", app(I, v("n")))], proj(0, v("t"), "Idx")))


@case("nanoda102", "the second field is the index: only provable", "R R")
def _(f):
    I = C("Idx")
    f.ind([("Idx", arrow(NAT, TYPE), [("Idx.mk", pis([("v", NAT), ("n", NAT)], app(I, v("n"))))])])
    bs = [("n", NAT), ("t", app(I, v("n")))]
    f.thm("same", pis(bs, eq(NAT, proj(1, v("t"), "Idx"), v("n"))), lams(bs, refl(NAT, v("n"))))


@case("nanoda102", "the same for a constructor application", "A R")
def _(f):
    I = C("Idx")
    f.ind([("Idx", arrow(NAT, TYPE), [("Idx.mk", pis([("v", NAT), ("n", NAT)], app(I, v("n"))))])])
    f.thm("same", eq(NAT, proj(1, app(C("Idx.mk"), nat(3), nat(4)), "Idx"), nat(4)), refl(NAT, nat(4)))


# nanoda 87: binder annotations of a recursor's motive.
@many("nanoda87", "A A", {"motive %s" % bi: bi for bi in ("default", "implicit", "strictImplicit", "instImplicit")}, prelude=False)
def _(f, bi):
    m, t = v("m"), v("t")
    f.ind([("False", PROP, [])], recs=[dict(name="False.rec", lps=["u"], minors=0, rules=[], type=pi("m", arrow(FALSE, sort("u")), pi("t", FALSE, app(m, t)), bi))])


# con-leche 5: the constructors' records in another order.
@case("conleche5", "constructor records in the other order", "A A")
def _(f):
    two(f, "B", "B.a", "B.b", change=lambda bl, f: bl["ctors"].reverse())


@case("conleche5", "the types in the other order", ". .")
def _(f):
    A, B = C("A"), C("B")
    f.ind([("A", TYPE, [("A.nil", A), ("A.mk", arrow(B, A))]), ("B", TYPE, [("B.mk", arrow(A, B))])], change=lambda bl, f: bl["types"].reverse())


@case("conleche5", "a constructor of another block's type", "R R")
def _(f):
    two(f, "B", "B.a", "B.b")
    f.ind([("A", TYPE, [("A.nil", C("A"))])], change=lambda bl, f: bl["ctors"].append(dict(bl["ctors"][0], induct=f.name("B"), name=f.name("B.c"), type=f.term(C("B")))))


# con-leche 11: a value by recursion over accessibility. Lean 4.38 has no such recursor.
@case("conleche11", "Acc.rec computes to 3", "A R")
def _(f):
    none = lams([("x", NAT), ("y", NAT)], FALSE)
    acc = app(C("Acc.intro", 1), NAT, none, nat(24), lams([("y", NAT), ("h", app(none, v("y"), nat(24)))], app(C("False.rec", 0), lam(
        "_", FALSE, app(C("Acc", 1), NAT, none, v("y"))), v("h"))))
    x = app(C("Acc.rec", 1, 1), NAT, none, lams([("x", NAT), ("_", app(C("Acc", 1), NAT, none, v("x")))], NAT), lams(
        [("x", NAT), ("h", pis([("y", NAT), ("_", app(none, v("y"), v("x")))], app(C("Acc", 1), NAT, none, v("y")))),
         ("ih", pis([("y", NAT), ("_", app(none, v("y"), v("x")))], NAT))], nat(3)), nat(24), acc)
    f.thm("t", eq(NAT, x, nat(3)), refl(NAT, nat(3)))


# lean4 5661: a structure with eta in a nested type, taken apart by the auxiliary recursor.
def struct_like(f):
    N, SL = C("Nested"), C("StructLike")
    SN = app(SL, N)
    f.ind([("StructLike", arrow(TYPE, TYPE), [("StructLike.mk", pi("a", TYPE, arrow(v("a"), app(SL, v("a")))))])], np=1)
    m1, m2, a_ = v("m1"), v("m2"), v("a")
    bs = [("m1", arrow(N, sort("u"))), ("m2", arrow(SN, sort("u"))), ("nest", pis([("a", SN), ("_", app(m2, a_))], app(m1, app(C("Nested.nest"), a_)))),
          ("other", app(m1, C("Nested.other"))), ("mk", pis([("a", N), ("_", app(m1, a_))], app(m2, app(C("StructLike.mk"), N, a_))))]
    call = lambda r: app(C(r, "u"), m1, m2, v("nest"), v("other"), v("mk"), a_)
    rec = dict(lps=["u"], minors=3, motives=2)
    f.ind([("Nested", TYPE, [("Nested.nest", arrow(SN, N)), ("Nested.other", N)])], nested=1, recs=[
        dict(rec, name="Nested.rec", type=pis(bs, pi("t", N, app(m1, v("t")))), rules=[
            ("Nested.nest", 1, lams(bs + [("a", SN)], app(v("nest"), a_, call("Nested.rec_1")))), ("Nested.other", 0, lams(bs, v("other")))]),
        dict(rec, name="Nested.rec_1", type=pis(bs, pi("t", SN, app(m2, v("t")))), rules=[
            ("StructLike.mk", 1, lams(bs + [("a", N)], app(v("mk"), a_, call("Nested.rec"))))])])
    tt2 = lambda A: lams([("_", A), ("_", BOOL)], TT)
    return SN, app(C("Nested.rec_1", 1), lam("_", N, BOOL), lam("_", SN, BOOL), tt2(SN), TT, tt2(N))


@many("5661", "A A", {"Nested.rec_1 on a variable": TT})
def _(f, want):
    SN, r = struct_like(f)
    f.thm("t", pi("x", SN, eq(BOOL, app(r, v("x")), want)), lam("x", SN, refl(BOOL, want)))


@case("5661", "Nested.rec_1 on a variable, wrong value", "R R")
def _(f):
    SN, r = struct_like(f)
    f.thm("t", pi("x", SN, eq(BOOL, app(r, v("x")), FF)), lam("x", SN, refl(BOOL, FF)))


@case("5661", "Nested.rec_1 without its major premise", ". .")
def _(f):
    SN, r = struct_like(f)
    f.thm("t", eq(arrow(SN, BOOL), r, lam("x", SN, TT)), refl(arrow(SN, BOOL), lam("x", SN, TT)))


# lean4 15643, lean4lean 66, comparator 93: rules that need constants the theorem does not name.
@many("15643", "A .", {"a theorem called %s" % n: n for n in ("foo", "qok", "a", "Z.last", "t1", "t2")})
def _(f, n):
    f.quots()
    E = app(C("Eq", 1), NAT)
    x, y, h = v("x"), v("y"), v("h")
    q = app(C("Quot.lift", 1, 1), NAT, E, NAT, lam("n", NAT, v("n")), lams([("x", NAT), ("y", NAT), ("h", app(E, x, y))], h), app(C("Quot.mk", 1), NAT, E, nat(3)))
    f.thm(n, eq(NAT, q, nat(3)), refl(NAT, nat(3)))


@case("15643", "the same with another value", "R R")
def _(f):
    f.quots()
    E = app(C("Eq", 1), NAT)
    x, y, h = v("x"), v("y"), v("h")
    q = app(C("Quot.lift", 1, 1), NAT, E, NAT, lam("n", NAT, v("n")), lams([("x", NAT), ("y", NAT), ("h", app(E, x, y))], h), app(C("Quot.mk", 1), NAT, E, nat(3)))
    f.thm("t", eq(NAT, q, nat(4)), refl(NAT, nat(4)))


CHARS = {n: app(C("Char.ofNat"), nat(ord(n))) for n in "abhi"}
def text_list(t):
    r = app(C("List.nil", 0), C("Char"))
    for ch in reversed(t):
        r = app(C("List.cons", 0), C("Char"), CHARS[ch], r)
    return r


@many("15643", "A A", {"String.ofList of %r" % t: t for t in ("", "a", "ab", "hi")})
def _(f, t):
    f.thm("t", eq(STRING, app(C("String.ofList"), text_list(t)), s(t)), refl(STRING, s(t)))


@many("15643", "R R", {"String.ofList of %r is %r" % x: list(x) for x in (("", "a"), ("a", ""), ("ab", "ba"), ("hi", "hia"))})
def _(f, x):
    f.thm("t", eq(STRING, app(C("String.ofList"), text_list(x[0])), s(x[1])), refl(STRING, s(x[1])))


# nanoda 88: rows that are stated twice under two numbers.
@case("nanoda88", "a name with two numbers", "A A")
def _(f):
    f.emit({"in": f.nn, "str": {"pre": 0, "str": "True"}})
    f.names[("True2",)] = f.nn
    f.nn += 1
    f.thm("t", C("True2"), INTRO)


@case("nanoda88", "a name with two numbers, declared again", "R R")
def _(f):
    f.emit({"in": f.nn, "str": {"pre": 0, "str": "False"}})
    f.names[("False2",)] = f.nn
    f.nn += 1
    f.ind([("False2", PROP, [("False2.mk", C("False2"))])])
    f.thm("bad", FALSE, C("False2.mk"))


@case("nanoda88", "a level parameter with two numbers", "A A")
def _(f):
    f.emit({"in": f.nn, "str": {"pre": 0, "str": "zz"}}), f.emit({"in": f.nn + 1, "str": {"pre": 0, "str": "zz"}})
    f.names[("z1",)], f.names[("z2",)] = f.nn, f.nn + 1
    f.nn += 2
    f.define("t", sort(("succ", "z1")), sort("z2"), ("z2",))


@case("nanoda88", "two level parameters that are one", "R R")
def _(f):
    f.emit({"in": f.nn, "str": {"pre": 0, "str": "zz"}}), f.emit({"in": f.nn + 1, "str": {"pre": 0, "str": "zz"}})
    f.names[("z1",)], f.names[("z2",)] = f.nn, f.nn + 1
    f.nn += 2
    f.define("t", sort(("succ", "z1")), sort("z1"), ("z1", "z2"))


@case("nanoda88", "a structure's name with two numbers in a projection", "A A")
def _(f):
    two_pairs(f)
    f.emit({"in": f.nn, "str": {"pre": 0, "str": "S1"}})
    f.names[("again",)] = f.nn
    f.nn += 1
    f.define("t", NAT, proj(0, C("s1"), "again"))


@case("nanoda88", "levels and terms with two numbers", "A A")
def _(f):
    for _ in range(2):
        f.emit({"il": f.nl, "succ": 0})
        f.nl += 1
    a, b_ = f.ne, f.ne + 1
    f.emit({"ie": a, "sort": f.nl - 1}), f.emit({"ie": b_, "sort": f.nl - 2})
    f.ne += 2
    f.define("t", ("ie", a), NAT)
    f.define("t2", ("ie", b_), C("t"))
    f.thm("t3", eq(sort(1), C("t"), C("t2"), 2), refl(sort(1), NAT, 2))


@case("nanoda88", "mdata around terms", "A A")
def _(f):
    f.ind([("T", TYPE, [("T.mk", arrow(md(NAT), C("T")))])])
    f.define("one", md(NAT), md(app(md(C("Nat.succ")), md(nat(0)))))
    f.thm("t", md(eq(md(NAT), md(C("one")), md(nat(1)))), md(refl(NAT, md(nat(1)))))


# Lean refuses these: it looks for the binders and the type itself.
@many("nanoda88", ". .", {"mdata around the type of %s" % k: k for k in ("a type", "a constructor", "a constructor without its fields")})
def _(f, k):
    ctor = arrow(NAT, md(C("T"))) if k.endswith("fields") else md(arrow(NAT, C("T"))) if k == "a constructor" else arrow(NAT, C("T"))
    f.ind([("T", md(TYPE) if k == "a type" else TYPE, [("T.mk", ctor)])], change=lambda bl, f: [t.update(numIndices=0) for t in bl["types"]])


# nanoda 25: isRec is one value for the whole block.
for r1_ in (True, False):
    for r2_ in (True, False):
        @case("nanoda25", "a block where only one type is recursive, isRec %s and %s" % (r1_, r2_), "A A" if r1_ and r2_ else ". .")
        def _(f, r=(r1_, r2_)):
            A, B = C("A"), C("B")
            f.ind([("A", TYPE, [("A.nil", A), ("A.mk", arrow(A, A))]), ("B", TYPE, [("B.mk", arrow(NAT, B))])],
                  change=lambda bl, f: [t.update(isRec=x) for t, x in zip(bl["types"], r)])


# ---------------------------------------------------------------------------
# nanoda 89: the height of a definition is a number of 32 bits.
@many("nanoda89", "A A", {"height %d" % n: n for n in (65535, 65536, 70000, 2**32 - 1)})
def _(f, n):
    f.define("t1", sort(1), sort(0), hints={"regular": n})
    f.define("t2", sort(1), C("t1"), hints={"regular": n})
    f.thm("t", eq(sort(1), C("t2"), sort(0), 2), refl(sort(1), sort(0), 2))


@many("nanoda89", ". .", {"height %d" % n: n for n in (2**32, 2**64)})
def _(f, n):
    f.define("t1", sort(1), sort(0), hints={"regular": n})
    f.thm("t", eq(sort(1), C("t1"), sort(0), 2), refl(sort(1), sort(0), 2))


# lean4export 48: a let whose value has another type than it says, which is gone
# once the value is put in.
@many("export48", "R R", {"%s of another type%s" % (k, w): [n, w] for k, n in (("let", False), ("have", True)) for w in ("", ", not used", ", in a type")})
def _(f, x):
    nondep, where = x
    if where == ", in a type":
        f.define("t", let("u", sort(1), sort(1), sort(2), nondep), sort(1))
    else:
        f.define("t", sort(2), let("u", sort(1), sort(1), sort(1) if where else v("u"), nondep))


@case("export48", "let of the right type", "A A")
def _(f):
    f.define("t", sort(3), let("u", sort(3), sort(2), v("u")))


# Arena 175: levels that are equal for all parameters. Lean 4.37 does not see it
# for four of the pairs; pluplu compares by the rules of 4.38 in both formats.
EQUAL_LEVELS = {
    "imax u 1 and max u 1": (("imax", "u", 1), ("max", "u", 1)),
    "imax u (v+1) and max u (v+1)": (("imax", "u", ("succ", "v")), ("max", "u", ("succ", "v"))),
    "imax u u and u": (("imax", "u", "u"), "u"),
    "imax u (imax v w) and imax (max u v) w": (("imax", "u", ("imax", "v", "w")), ("imax", ("max", "u", "v"), "w")),
    "max u (imax u v) and max u v": (("max", "u", ("imax", "u", "v")), ("max", "u", "v")),
}
OTHER_LEVELS = {
    "imax u v and max u v": (("imax", "u", "v"), ("max", "u", "v")),
    "imax u v and imax v u": (("imax", "u", "v"), ("imax", "v", "u")),
    "imax (u+1) u and u+1": (("imax", ("succ", "u"), "u"), ("succ", "u")),
    "imax (u+1) u and u": (("imax", ("succ", "u"), "u"), "u"),
    "max 1 (imax u v) and max 1 (max u v)": (("max", 1, ("imax", "u", "v")), ("max", 1, ("max", "u", "v"))),
}


def level_pair(f, x):
    l, m = x
    f.define("t", sort(("succ", m)), sort(l), lps=["u", "v", "w"])


many("arena175", ". .", EQUAL_LEVELS)(level_pair)
many("arena175", "R R", OTHER_LEVELS)(level_pair)


# lean4 17556: a release that defines what Nat.lor stands on in another way. The
# bundled con-leche and con-ron, which know Nat.lor by its text, refuse every file
# of that release. A definition moves to another name here, and the old name stands
# for it; the file is as honest as before.
def moved(f, name):
    n = f.names[tuple(name.split("."))]
    at = [i for i, r in enumerate(f.rows) if r.startswith('{"def"') and json.loads(r)["def"]["name"] == n]
    row = json.loads(f.rows.pop(at[0]))["def"]
    other = f.name(name + ".old")
    f.emit({"def": dict(row, all=[other], name=other)})
    f.emit({"def": dict(row, hints="abbrev", value=f.row("const", {"name": other, "us": [f.level(".".join(k)) for k in f.names for p in row["levelParams"] if f.names[k] == p]}))})


@many("17556", "a a", {"%s in two steps, %s" % (d, w): [d, x, y, z] for d in ("WellFounded.Nat.fix", "Nat.bitwise", "Nat.lor") for w, x, y, z in (
    ("nothing computed", None, None, None), ("5 ||| 6 = 7", 5, 6, 7), ("2^70 ||| 1", 2**70, 1, 2**70 + 1))})
def _(f, c):
    moved(f, c[0])
    if c[1]:
        f.thm("t", eq(NAT, app(C("Nat.lor"), nat(c[1]), nat(c[2])), nat(c[3])), refl(NAT, nat(c[3])))


@many("17556", "R R", {"%s in two steps, 5 ||| 6 = 3" % d: d for d in ("WellFounded.Nat.fix", "Nat.bitwise", "Nat.lor")})
def _(f, d):
    moved(f, d)
    f.thm("t", eq(NAT, app(C("Nat.lor"), nat(5), nat(6)), nat(3)), refl(NAT, nat(3)))


# ---------------------------------------------------------------------------
# Honest declarations whose files Lean has to write: with --lean only, as `lean`
# and `leanexport` are looked for beside the two checkers.
#
# Not here, as neither Lean nor pluplu finishes it: 16170 with 2^64 - 1 in place
# of 30000. The subtraction is then done in unary; memory grows by 250 MB a second.
HONEST = r'''
import Lean
open Lean Elab Term Meta in
/-- Leaves it to the kernel whether `t` has the type `ty`. -/
elab "trust% " t:term " as " ty:term : term => do
  let e ← elabTerm t none
  let ty ← elabType ty
  synthesizeSyntheticMVarsNoPostponing
  mkExpectedTypeHint (← instantiateMVars e) (← instantiateMVars ty)

set_option debug.skipKernelTC true
set_option maxRecDepth 100000

-- lean4 16312
namespace R16312
structure R where
  x : BitVec 16
  y : Nat
structure S where
  r : R
  n : Nat
theorem two (t : S) : (S.mk (R.mk (2#16 - 1#16) t.r.y) t.n).r.y = t.r.y := Eq.refl t.r.y
theorem one (t : R) : (R.mk (2#16 - 1#16) t.y).y = t.y := Eq.refl t.y
theorem lit (t : S) : (S.mk (R.mk 1#16 t.r.y) t.n).r.y = t.r.y := Eq.refl t.r.y
end R16312

-- lean4 15822
namespace R15822
inductive T where
  | leaf : T
  | node : List T → T
mutual
def f : T → Nat
  | .node [_, t] =>
      match t with
      | .node [u] => g u
      | _ => 0
  | _ => 0
def g : T → Nat
  | .node [t] => f t
  | _ => 0
end
theorem good (a t : T) (h : f (.node [a, t]) = 0) :
    (match (generalizing := false) t with | .node [u] => g u | _ => 0) = 0 := by
  unfold f at h
  exact h
theorem bad (a t : T) (h : f (.node [a, t]) = 0) :
    (match (generalizing := false) t with | .node [u] => g u | _ => 0) = 0 := by
  exact trust% h as ((match (generalizing := false) t with | .node [u] => g u | _ => 0) = 0)
end R15822

-- lean4 16170
namespace R16170
theorem small (x : BitVec 64) : (x + BitVec.ofNat 64 30000).toNat = (x.toNat + (BitVec.ofNat 64 30000).toNat) % 2^64 := rfl
end R16170

-- lean4 11544
namespace R11544
theorem eager (a b : UInt64) (h : a = b) :
  (fun x => if x < x + (-15 : UInt64) then x else 0) a =
  (fun x => if x < x + (-15 : UInt64) then x else 0) b :=
  Eq.ndrec (motive := fun c => (fun x => if x < x + (-15 : UInt64) then x else 0) a = (fun x => if x < x + (-15 : UInt64) then x else 0) c)
    (Eq.refl ((fun x => if x < x + (-15 : UInt64) then x else 0) a)) h
theorem works (a b : UInt64) (h : a = b) :
  (if a < a + (-15 : UInt64) then a else 0) =
  (if b < b + (-15 : UInt64) then b else 0) :=
  ite_congr (congr (congrArg (· < ·) h) (congrArg (· + -15) h)) (fun _ => h) (fun _ => rfl)
end R11544

-- lean4 16768
namespace R16768
def f (x : Nat) : Nat :=
  if x = 0 then 0
  else
    let y := x - 1
    have : f y = f (x - 1) := rfl
    f y
def g (x : Nat) : { p : Nat // p ≤ x } :=
  if x = 0 then ⟨0, Nat.zero_le x⟩
  else
    let y := x - 1
    let r := g y
    ⟨r.1, by have := r.2; omega⟩
end R16768

-- lean4 16880, smaller
namespace R16880
abbrev b0 (a : Nat) : Prop := a = a
abbrev b1 (a : Nat) : Prop := b0 (2 * a) ∧ b0 (2 * a + 1)
abbrev b2 (a : Nat) : Prop := b1 (2 * a) ∧ b1 (2 * a + 1)
abbrev b3 (a : Nat) : Prop := b2 (2 * a) ∧ b2 (2 * a + 1)
abbrev b4 (a : Nat) : Prop := b3 (2 * a) ∧ b3 (2 * a + 1)
abbrev b5 (a : Nat) : Prop := b4 (2 * a) ∧ b4 (2 * a + 1)
abbrev b6 (a : Nat) : Prop := b5 (2 * a) ∧ b5 (2 * a + 1)
abbrev b7 (a : Nat) : Prop := b6 (2 * a) ∧ b6 (2 * a + 1)
abbrev b8 (a : Nat) : Prop := b7 (2 * a) ∧ b7 (2 * a + 1)
structure Box where
  p : Prop
  q : Prop
def two : Nat := 2
def mkBox (a : Nat) : Box := ⟨b8 a, True⟩
theorem first (h : (mkBox two).p) (k : (mkBox 2).p → (mkBox two).p → Prop) (r : ∀ x y, k x y) : k h h ∧ k h h := And.intro (r h h) (r h h)
end R16880

-- lean4 16613
namespace R16613
structure PSet (α : Type) where
  Mem : α → Prop
def slow (n : Nat) : PSet Nat := ⟨fun a => a = 2 ^ (2 ^ n) % 7⟩
def s1 (n : Nat) : PSet Nat := slow n
def s2 (n : Nat) : PSet Nat := slow n
theorem same (a : Nat) (h : (s1 32).Mem a) : (s2 32).Mem a := h
end R16613
'''
FROM_LEAN = {
    "R16312.two": "A", "R16312.one": "A", "R16312.lit": "A", "R15822.good": "A", "R15822.bad": "R", "R16170.small": "A",
    "R11544.eager": "A", "R11544.works": "A", "R16768.f": "A", "R16768.g": "A", "R16880.first": "A", "R16613.same": "A",
}


def from_lean(checker, folder):
    """Compiles HONEST and yields each declaration with its file."""
    bin = os.path.dirname(os.path.abspath(checker))
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, "Honest.lean"), "w") as f:
        f.write(HONEST)
    env = dict(os.environ, LEAN_PATH=folder, LEAN_SYSROOT=os.path.dirname(bin), PATH=bin + ":" + os.environ["PATH"])
    subprocess.run([bin + "/lean", "-o", "Honest.olean", "Honest.lean"], cwd=folder, env=env, check=True)
    for name, want in FROM_LEAN.items():
        path = os.path.join(folder, name + ".ndjson")
        with open(path, "wb") as f:
            subprocess.run([bin + "/leanexport", "Honest", "--", name], stdout=f, env=env, check=True)
        yield name, want, path


# ---------------------------------------------------------------------------

def run(cmd, env=None):
    """The exit code ("time" if there is none within the limit), what it said, and the seconds."""
    e = dict(os.environ)
    e.update(env or {})
    t = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, env=e, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return "time", "", time.time() - t
    return p.returncode, (p.stdout + p.stderr).decode("utf8", "replace").strip(), time.time() - t


def option(args, name, n):
    """Takes the option and its n values out of the arguments."""
    if name not in args:
        return None
    i = args.index(name)
    values = args[i + 1:i + 1 + n]
    del args[i:i + 1 + n]
    return values


def judge(job):
    """Runs one file; gives what is wrong, whether Lean says otherwise, and a line about it."""
    binary, checker, path, want = job
    got = [run([binary, "-v", "-j", "1", path], e) for e in ({}, {"PLU_BOTH": "1"}, {"PLU_FAST": "0"})]
    codes = [g[0] for g in got]
    bad = []
    if any(c not in (0, 1, 2, "time") for c in codes):
        bad.append("crash")
    if "time" in codes and want != "t":
        bad.append("no verdict in %d s" % LIMIT)
    if want == "R" and 0 in codes:
        bad.append("FALSE ACCEPT")
    if want == "A" and codes != [0, 0, 0]:
        bad.append("not accepted")
    if want in ("a", "t") and 1 in codes:
        bad.append("rejected")
    if 0 in codes and 1 in codes:
        bad.append("the modes disagree")
    if "disagreements" in got[1][1] and " 0 disagreements" not in got[1][1]:
        bad.append("the kernels disagree")
    line = "want %s got %s" % (want, "".join("ARD"[c] if c in (0, 1, 2) else "(%s)" % c for c in codes))
    other, note = False, ""
    if checker:
        r = run([checker, "--from-export", path])
        said = {0: "A", 1: "R"}.get(r[0], "no verdict" if r[0] == "time" else "exit %d" % r[0])
        note = " ".join(r[1].split("\n")[-6:]).replace("Lean default kernel rejects the solution: while replaying declaration", "")
        other = r[0] != "time" and (said == "A") != (codes[0] == 0)
        line += " lean " + said
    line += " %.1fs" % max(g[2] for g in got)
    line += " <<<<<< " + ", ".join(bad) if bad else " ~~ not as Lean" if other else ""
    return bad, other, "%s | %s | %s" % (line, got[0][1].split("\n")[-1][:110], note[:120])


def main():
    args = sys.argv[1:]
    table = option(args, "--table", 0) is not None
    first = (option(args, "--from", 1) or [None])[0]
    lean = option(args, "--lean", 2)
    lean = {"3.2.0": lean[0], "3.1.0": lean[1]} if lean else {}
    only = (option(args, "--only", 1) or [""])[0]
    keep = (option(args, "--keep", 1) or [None])[0]
    if len(args) not in (2, 3):
        sys.exit(__doc__)
    binary, File.preludes = args[:2]
    jobs = int(args[2]) if len(args) > 2 else 1
    os.makedirs(keep, exist_ok=True) if keep else None
    with tempfile.TemporaryDirectory() as folder:
        return check(binary, jobs, lean, only, first, table, keep or folder)


def check(binary, jobs, lean, only, first, table, out):
    def files():
        skip = first
        for issue, label, want, prelude, fn in CASES:
            if skip and issue != skip or only not in "%s: %s" % (issue, label):
                continue
            skip = None
            for version, w in zip(VERSIONS, want):
                if w == "-":
                    continue
                f = File(version, prelude)
                text = fn(f)
                if not isinstance(text, (str, bytes)):
                    text = f.text()
                safe = "".join(ch if ch.isalnum() else "-" for ch in "%s %s" % (issue, label))
                while "--" in safe:
                    safe = safe.replace("--", "-")
                path = os.path.join(out, "%s-%s.ndjson" % (safe.strip("-"), version[:3]))
                with open(path, "wb") as g:
                    g.write(text if isinstance(text, bytes) else text.encode("utf8", "surrogatepass"))
                yield issue, label, version, w, path
        if not first and only in "from Lean":
            for version, checker in lean.items():
                for name, w, path in from_lean(checker, os.path.join(out, "lean-" + version[:3])):
                    yield name[1:].split(".")[0], "from Lean: " + name.split(".")[1], version, w, path

    wrong = 0
    all_ = list(files())
    with Pool(jobs) as pool:
        verdicts = pool.imap(judge, [(binary, lean.get(version), path, want) for _, _, version, want, path in all_])
        for (issue, label, version, _, _), (bad, other, line) in zip(all_, verdicts):
            wrong += bool(bad)
            if table or bad or other:
                print("%-8s %-56s %s %s" % (issue, label[:56], version[:3], line), flush=True)
    print("%d files, %d wrong" % (len(all_), wrong))
    return 1 if wrong or not all_ else 0


if __name__ == "__main__":
    sys.exit(main())
