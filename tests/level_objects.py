#!/usr/bin/env python3
"""How a universe level is written in a recursor that the kernel makes.

usage: level_objects.py BINARY [CASES [LEANCHECKER [LEANCHECKER_31]]]

A recursor is compared as written with the one in the file. Some of its levels come
out of a substitution: the type of a field is unfolded, or a nested type gets its
levels. There Lean keeps a level like `max c c` if its parts are the very objects
that they were, and otherwise writes it shorter. So it matters whether `max p q` is
still the row of the file or a new object that says the same.

Here levels are objects, one for each row, and `instantiate` does what Lean does with
them. That says how the recursor has to be stated. The other ways to write it, with
no level made shorter, or all of them, or by what the parts say, are wrong.

A right file has to be accepted, and a wrong one not. PluPlu may decline a file with
two rows that say the same. The rest that it declines is counted.
The optional oracles must have --from-export, for format 3.2 and for 3.1. Lean 4.37
does not see that some levels with imax are equal, and then refuses a term in the file.
"""
import collections
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from left_out import TYPE, app, lam, pi, v
from many import FLAGS, binders
from nested_names import OLD_FLAGS

WAYS = [{}, {"PLU_FAST": "0"}, {"PLU_BOTH": "1"}, {"PLU_COLD": "2", "PLU_CHUNK": "1000"}]


# ---- levels, as Lean's kernel/level.cpp has them
class Level:
    __slots__ = ("kind", "a", "b", "says")

    def __init__(self, kind, a=None, b=None):
        self.kind, self.a, self.b = kind, a, b
        self.says = (kind,) + tuple(x.says if isinstance(x, Level) else x for x in (a, b) if x is not None)


def base(l):
    k = 0
    while l.kind == "succ": l, k = l.a, k + 1
    return l, k


def never_zero(l):
    return l.kind == "succ" or l.kind == "max" and (never_zero(l.a) or never_zero(l.b)) or l.kind == "imax" and never_zero(l.b)


def mk_max(l, r):
    (x, i), (y, j) = base(l), base(r)
    if x.kind == y.kind == "zero": return l if i >= j else r
    if l.says == r.says: return l
    if l.kind == "zero": return r
    if r.kind == "zero": return l
    if r.kind == "max" and l.says in (r.a.says, r.b.says): return r
    if l.kind == "max" and r.says in (l.a.says, l.b.says): return l
    if x.says == y.says: return l if i > j else r
    return Level("max", l, r)


def mk_imax(l, r):
    if never_zero(r): return mk_max(l, r)
    if r.kind == "zero" or l.kind == "zero" or l.says == ("succ", ("zero",)): return r
    if l.says == r.says: return l
    return Level("imax", l, r)


def instantiate(l, vals, same=lambda is_, was: is_ is was, shorter=True):
    if l.kind == "param": return vals.get(l.a, l)
    if l.kind == "zero": return l
    a = instantiate(l.a, vals, same, shorter)
    if l.kind == "succ": return l if same(a, l.a) else Level("succ", a)
    b = instantiate(l.b, vals, same, shorter)
    if same(a, l.a) and same(b, l.b): return l
    if not shorter: return Level(l.kind, a, b)
    return (mk_max if l.kind == "max" else mk_imax)(a, b)


OTHERS = [lambda l, vals: instantiate(l, vals, shorter=False),
          lambda l, vals: instantiate(l, vals, same=lambda is_, was: is_.kind == "zero" or is_.says == ("succ", ("zero",))),
          lambda l, vals: instantiate(l, vals, same=lambda is_, was: is_.says == was.says)]


# ---- files
def const(name, levels=()):
    return ("const", name, tuple(levels))


def names_of(bs):
    return [v(x) for x, *_ in bs]


class File:
    def __init__(self, version):
        self.old = version == "3.1.0"
        self.rows = [{"meta": {"format": {"version": version}}}]
        self.names, self.terms, self.ids, self.first = {"": 0}, {}, {}, {}
        zero = Level("zero")
        self.ids[id(zero)], self.first[zero.says], self.levels = 0, zero, [zero]
        self.declare("axiom", "B", ["v"], TYPE)
        self.declare("axiom", "P", ["v"], pi("f", pi("x", const("B", [self.param("v")]), pi("y", TYPE, TYPE)), TYPE))

    def name(self, s):
        if s not in self.names:
            pre, _, last = s.rpartition(".")
            p = self.name(pre)
            self.names[s] = len(self.names)
            self.rows.append({"in": self.names[s], "str": {"pre": p, "str": last}})
        return self.names[s]

    def twin(self, l):
        """A new row that says what l says: another object."""
        new = Level(l.kind, l.a, l.b)
        self.ids[id(new)] = len(self.levels)
        self.levels.append(new)
        self.rows.append({"il": self.ids[id(new)], l.kind: self.name(l.a) if l.kind == "param" else self.ids[id(l.a)] if l.kind == "succ"
                          else [self.ids[id(l.a)], self.ids[id(l.b)]]})
        return new

    def row(self, l):
        """The first row that says what l says."""
        if l.says not in self.first:
            parts = [self.row(x) if isinstance(x, Level) else x for x in (l.a, l.b)]
            self.first[l.says] = self.twin(Level(l.kind, *parts))
        return self.first[l.says]

    def param(self, p):
        return self.row(Level("param", p))

    def number(self, n):
        l = self.levels[0]
        for _ in range(n): l = self.row(Level("succ", l))
        return l

    def expr(self, kind, data):
        key = json.dumps([kind, data], sort_keys=True)
        if key not in self.terms:
            self.terms[key] = len(self.terms)
            self.rows.append({"ie": self.terms[key], kind: data})
        return self.terms[key]

    def term(self, t, scope=()):
        k = t[0]
        if k == "v": return self.expr("bvar", scope.index(t[1]))
        if k == "const": return self.expr("const", dict(name=self.name(t[1]), us=[self.ids[id(l)] for l in t[2]]))
        if k == "sort": return self.expr("sort", self.ids[id(t[1] if isinstance(t[1], Level) else self.number(t[1]))])
        if k == "app": return self.expr("app", dict(fn=self.term(t[1], scope), arg=self.term(t[2], scope)))
        return self.expr(k, dict(name=0, binderInfo="default", type=self.term(t[2], scope), body=self.term(t[3], (t[1],) + scope)))

    def declare(self, kind, name, ps, ty, value=None):
        n, ps, ty = self.name(name), [self.name(p) for p in ps], self.term(ty)
        if kind == "axiom": self.rows.append({kind: dict(name=n, type=ty, levelParams=ps, isUnsafe=False)})
        else: self.rows.append({kind: dict(name=n, type=ty, value=self.term(value), all=[n], hints="abbrev", levelParams=ps, safety="safe")})

    def inductive(self, name, ps, params, ctors, aux=(), reflexive=False):
        """One type in Type. ctors: (name, fields); a field: (name, type, None or (binders, number of the type that it leads to)).
        aux: (nested type, [(name of the constructor, the constructor with its parameters, fields)])"""
        us, u = [self.param(p) for p in ps], self.param("u")
        me = app(const(name, us), *names_of(params))
        types = [(me, [(name + "." + k, app(const(name + "." + k, us), *names_of(params)), fields) for k, fields in ctors])] + list(aux)
        rec = lambda i: name + ".rec" + ("_%d" % i if i else "")
        first = list(params) + [("M%d" % i, pi("t", t, ("sort", u))) for i, (t, _) in enumerate(types)]
        minors, rules = [], []
        for i, (_, cs) in enumerate(types):
            for cname, cterm, fields in cs:
                m, fs = "m%d" % len(minors), [f[:2] for f in fields]
                ihs = [(f + "_ih", binders(pi, r[0], app(v("M%d" % r[1]), app(v(f), *names_of(r[0]))))) for f, _, r in fields if r]
                minors.append((m, binders(pi, fs + ihs, app(v("M%d" % i), app(cterm, *names_of(fs))))))
                rules.append((i, cname, fs, lambda all_, m=m, fields=fields: app(v(m), *names_of(fields), *[
                    binders(lam, r[0], app(const(rec(r[1]), [u] + us), *all_, app(v(f), *names_of(r[0])))) for f, _, r in fields if r])))
        first += minors
        n, lps = self.name(name), [self.name(p) for p in ps]
        both = dict(isUnsafe=False, numParams=len(params))
        flags = {**(OLD_FLAGS if self.old else FLAGS), "isRec": any(r for _, fields in ctors for _, _, r in fields), "numNested": len(aux)}
        if self.old: flags["isReflexive"] = reflexive
        self.rows.append({"inductive": {
            "types": [{**flags, **both, "all": [n], "ctors": [self.name(name + "." + k) for k, _ in ctors], "name": n, "levelParams": lps,
                       "type": self.term(binders(pi, params, TYPE))}],
            "ctors": [{**both, "cidx": i, "induct": n, "levelParams": lps, "name": self.name(name + "." + k), "numFields": len(fields),
                       "type": self.term(binders(pi, list(params) + [f[:2] for f in fields], me))} for i, (k, fields) in enumerate(ctors)],
            "recs": [{**both, "all": [n], "k": False, "levelParams": [self.name("u")] + lps, "name": self.name(rec(i)), "numIndices": 0,
                      "numMinors": len(minors), "numMotives": len(types), "type": self.term(binders(pi, first + [("t", t)], app(v("M%d" % i), v("t")))),
                      "rules": [dict(ctor=self.name(k), nfields=len(fs), rhs=self.term(binders(lam, first + fs, body(names_of(first)))))
                                for j, k, fs, body in rules if j == i]} for i, (t, _) in enumerate(types)]}})

    def text(self):
        return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.rows)


def case(f, i, shape, X, Y, S, way):
    """T_i with a field in which the level X comes out of one substitution or two; `way` says how the recursor writes it."""
    ps, A = ["p", "q"], [("A", TYPE)]
    n = lambda s: "%s%d" % (s, i)
    # Where there are two substitutions, the second gets what the first has made.
    Y1 = S if shape in ("unfolded", "nested") else [instantiate(y, dict(zip(ps, S))) for y in Y]
    Z = f.row(way(X, dict(zip(ps, Y1))))
    us = [f.param(p) for p in ps]
    T = const(n("T"), us)
    if shape.startswith("unfolded"):
        f.declare("def", n("F"), ps, pi("A", TYPE, TYPE), lam("A", TYPE, pi("x", const("B", [X]), v("A"))))
        F = const(n("F"), S)
        if shape == "unfolded twice":
            f.declare("def", n("G"), ps, pi("A", TYPE, TYPE), lam("A", TYPE, app(const(n("F"), Y), v("A"))))
            F = const(n("G"), S)
        f.inductive(n("T"), ps, [], [("mk", [("a", app(F, T), ([("z", const("B", [Z]))], 0))])])
    elif shape == "nested":
        f.inductive(n("J"), ps, A, [("mk", [("a", v("A"), None), ("x", const("B", [X]), None)])])
        J = app(const(n("J"), S), T)
        f.inductive(n("T"), ps, [], [("mk", [("a", J, ([], 1))])],
                    [(J, [(n("J") + ".mk", app(const(n("J") + ".mk", S), T), [("a", T, ([], 0)), ("x", const("B", [Z]), None)])])])
    elif shape == "nested twice":
        f.inductive(n("K"), ps, A, [("mk", [("a", v("A"), None), ("x", const("B", [X]), None)])])
        f.inductive(n("J"), ps, A, [("mk", [("a", app(const(n("K"), Y), v("A")), None)])])
        J, Ys = app(const(n("J"), S), T), [f.row(y) for y in Y1]
        K = app(const(n("K"), Ys), T)
        f.inductive(n("T"), ps, [], [("mk", [("a", J, ([], 1))])],
                    [(J, [(n("J") + ".mk", app(const(n("J") + ".mk", S), T), [("a", K, ([], 2))])]),
                     (K, [(n("K") + ".mk", app(const(n("K") + ".mk", Ys), T), [("a", T, ([], 0)), ("x", const("B", [Z]), None)])])])
    else:                                                  # out of the rule of a recursor
        W, two = const(n("W"), us), f.number(2)
        f.inductive(n("W"), ps, [], [("mk", [("a", pi("x", const("B", [X]), W), ([("x", const("B", [X]))], 0))])], reflexive=True)
        f.declare("axiom", n("w"), ps, pi("x", const("B", [X]), W))
        fun = pi("y", TYPE, TYPE)

        def folded(ls, l, last):
            m = lam("f", pi("x", const("B", [l]), const(n("W"), ls)), lam("h", pi("x", const("B", [l]), fun), lam("A", TYPE, pi(
                "x", app(const("P", [l]), v("h")), v("A")))))
            return app(const(n("W") + ".rec", [two] + list(ls)), lam("x", const(n("W"), ls), fun), m, last)

        f.declare("def", n("F"), ps, pi("A", TYPE, TYPE), lam("A", TYPE, app(folded(us, X, app(const(n("W") + ".mk", us), const(n("w"), us))), v("A"))))
        f.declare("def", n("G"), ps, pi("A", TYPE, TYPE), lam("A", TYPE, app(const(n("F"), Y), v("A"))))
        Ys, good = [f.row(y) for y in Y1], f.row(instantiate(X, dict(zip(ps, Y1))))
        dom = app(const("P", [good]), lam("x", const("B", [Z]), folded(Ys, good, app(const(n("w"), Ys), v("x")))))
        f.inductive(n("T"), ps, [], [("mk", [("a", app(const(n("G"), S), T), ([("z", dom)], 0))])])


SHAPES = ("unfolded", "nested", "unfolded twice", "nested twice", "rule")


def draw(rng, f):
    """The levels of one case: many that Lean may write shorter, and values that give back what was there."""
    p, q = f.param("p"), f.param("q")
    new = lambda *x: f.row(Level(*x))

    def some(deep):
        k = rng.choice(("p", "q", "p", "q", "n", "succ", "max", "max", "imax", "imax") if deep else "ppqqn")
        if k in "pq": return p if k == "p" else q
        if k == "n": return f.number(rng.randrange(3))
        return new(k, some(deep - 1)) if k == "succ" else new(k, some(deep - 1), some(deep - 1))

    def parts(l):
        return [l] + [x for y in (l.a, l.b) if isinstance(y, Level) for x in parts(y)]

    c, d, k, k2 = some(2), some(1), rng.choice(("max", "imax")), rng.choice(("max", "imax"))
    X = rng.choice((lambda: new(k, c, c), lambda: new(k, c, new(k2, c, d)), lambda: new(k, new(k2, d, c), c), lambda: new(k, f.number(rng.randrange(2)), c),
                    lambda: new(k, c, f.number(0)), lambda: new(k, new("succ", c), c), lambda: new("succ", new(k, c, c)), lambda: new(k2, new(k, c, c), d),
                    lambda: new(k, new(k2, c, d), new(k2, c, d)), lambda: c))()

    def values(X):
        way = rng.randrange(6)
        if way == 0: return [p, q]
        if way == 1: return [q, p]
        inside = parts(X)
        if way < 4: return [rng.choice(inside), rng.choice(inside + [p, q, f.number(1)])]
        return [rng.choice((p, some(2))), rng.choice((q, some(2)))]

    Y = values(X)
    return X, Y, values(rng.choice([X] + Y))


def main():
    binary, count = os.path.abspath(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 400
    oracles = {"3.2.0": sys.argv[3] if len(sys.argv) > 3 else "", "3.1.0": sys.argv[4] if len(sys.argv) > 4 else ""}
    tally, bad = collections.Counter(), []

    def ask(cmd, path, env={}):
        try: r = subprocess.run([*cmd, path], env={**os.environ, **env}, capture_output=True, text=True, timeout=300)
        except subprocess.TimeoutExpired: return "time"
        return "blind" if r.returncode and "type mismatch" in r.stdout + r.stderr else r.returncode

    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as pool:
        def write(name, version, seeds, way=instantiate, twin=False):
            f = File(version)
            for i, seed in enumerate(seeds):
                rng = random.Random(seed)
                X, Y, S = draw(rng, f)
                if twin: S = [f.twin(x) if x.kind != "zero" and rng.randrange(3) else x for x in S]
                case(f, i, SHAPES[seed % len(SHAPES)], X, Y, S, way)
            path = Path(folder) / (name + ".ndjson")
            path.write_text(f.text())
            return path

        def one(version, seed, twin):
            """One case in a file of its own: the right way, and each other way that says something else."""
            out, texts = [], {}
            for i, way in enumerate([instantiate] + OTHERS):
                path = write("%s-%d-%d-%d" % (version, seed, twin, i), version, [seed], way, twin)
                text = path.read_text()
                if text in texts: path.unlink(); continue
                texts[text] = i
                got = {str(e): ask([binary, "-j", "4"], path, e) for e in WAYS}
                if oracles[version] and (i or twin or version == "3.1.0"): got["Lean"] = ask([oracles[version], "--from-export"], path)
                out.append((version, seed, twin, i, got))
                path.unlink()
            return out

        def together(version, seeds):
            path = write("%s-%d-all" % (version, seeds[0]), version, seeds)
            got = {"Lean": ask([oracles[version], "--from-export"], path)}
            path.unlink()
            return [(version, seeds, False, 0, got)]

        jobs = [pool.submit(one, version, seed, twin) for version in ("3.2.0", "3.1.0") for seed in range(count) for twin in (False, True)
                if not twin or seed % 4 == 0]
        jobs += [pool.submit(together, "3.2.0", list(range(s, min(s + 50, count)))) for s in range(0, count, 50) if oracles["3.2.0"]]
        for job in jobs:
            for version, seed, twin, i, got in job.result():
                for who, code in got.items():
                    lean = who == "Lean"
                    tally["runs of Lean" if lean else "runs"] += 1
                    fine = code == 0 if i == 0 else code != 0 if lean else code in (1, 2)
                    if i == 0 and code == 2 and not lean:
                        tally["declined, with two rows that say the same" if twin else "declined"] += 1
                        fine = True
                    if i == 0 and code == "blind" and lean and version == "3.1.0":
                        tally["not equal for Lean 4.37"] += 1
                        fine = True
                    if not fine:
                        bad.append((version, seed if isinstance(seed, int) else "%d to %d" % (seed[0], seed[-1]), SHAPES[seed % 5] if isinstance(seed, int) else "",
                                    "twin" if twin else "", ["right", "never shorter", "always shorter", "by what it says"][i], who, code))
    for b in bad[:20]: print("WRONG:", *b)
    print(", ".join("%s %d" % x for x in sorted(tally.items())) + ", wrong %d" % len(bad))
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
