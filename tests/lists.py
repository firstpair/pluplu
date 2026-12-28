#!/usr/bin/env python3
"""Shortcuts for functions on lists, where only a part of the list is known.

usage: lists.py BINARY [JOBS [COUNT [SEED]]]

COUNT: so many files, half of them with twelve right claims, half with a doubtful one.

Both kernels compute List.set, List.length and others at once, in the same way.
So one of them does not check the other. Here are random terms with these
functions, with variables for lists, numbers and truth values. Each is claimed
to be equal by definition to what a few steps of computation make of it, often
with a slip: one place too far, two arguments in the wrong order, and so on.
A claim that is accepted has to hold when the variables get values. And the
answer has to be the same when the functions have other names, by which no
shortcut knows them. That goes for the fast kernel alone, too: where it is
wrong it mostly gives up, and then the other one still finds the right answer.
"""
from multiprocessing import Pool
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import app, c, lam, pi, proj, v
from lookalikes import File, LEVEL1, PROP, SORTU, TYPE, TYPEU, U, cl

UP, U1 = 4, 6  # the levels u + 1 and u_1
NAT, BOOL, A = c("Nat"), c("Bool"), v("A")
LIST = app(cl("List", U), A)
NATS = app(cl("List", 0), NAT)
SHORT = "List.length List.concat List.set List.getD List.elem List.get!Internal Nat.add Nat.beq".split()
PLAIN = {s: s.replace("List", "Liste").replace("Nat", "Zahl") for s in SHORT}


class Numbers(File):
    def term(self, t, scope=()):
        return self.row("natVal", str(t[1])) if t[0] == "nat" else super().term(t, scope)


def recursor(f):
    """State List.rec: the checker supplies only those of types without parameters."""
    nil, cons = app(cl("List.nil", U), A), lambda h, t: app(cl("List.cons", U), A, h, t)
    of = lambda t: app(v("M"), t)
    step = pi("h", A, pi("t", LIST, pi("r", of(v("t")), of(cons(v("h"), v("t"))))))
    front = [("A", TYPEU), ("M", pi("l", LIST, ("sort", U1))), ("a", of(nil)), ("s", step)]

    def under(binder, more, body):
        for x, ty in reversed(front + more):
            body = binder(x, ty, body)
        return f.term(body)
    again = app(cl("List.rec", U1, U), A, v("M"), v("a"), v("s"), v("t"))
    block = f.rows[-1]["inductive"]
    block["recs"] = [dict(all=block["types"][0]["all"], isUnsafe=False, k=False, levelParams=[f.name("u_1"), f.name("u")], name=f.name("List.rec"),
                          numIndices=0, numMinors=2, numMotives=1, numParams=1, type=under(pi, [("l", LIST)], of(v("l"))),
                          rules=[dict(ctor=f.name("List.nil"), nfields=0, rhs=under(lam, [], v("a"))),
                                 dict(ctor=f.name("List.cons"), nfields=2, rhs=under(
                                     lam, [("h", A), ("t", LIST)], app(v("s"), v("h"), v("t"), again)))])]
    # what it is made of has to come before it
    f.rows.append(f.rows.pop(f.rows.index({"inductive": block})))


def signature(f):
    f.rows += [{"il": 5, "max": [1, U]}, {"il": U1, "param": f.name("u_1")}]
    same = lambda x, y: app(cl("Same", U), A, x, y)
    f.block("Same", pi("A", SORTU, pi("a", A, pi("b", A, PROP))),
            [("Same.refl", pi("A", SORTU, pi("a", A, same(v("a"), v("a")))))], params=2, indices=1, levels=True, k=True)
    f.block("Nat", TYPE, [("Nat.zero", NAT), ("Nat.succ", pi("n", NAT, NAT))], rec=True)
    f.block("Bool", TYPE, [("Bool.false", BOOL), ("Bool.true", BOOL)])
    f.block("List", pi("A", TYPEU, TYPEU), [("List.nil", pi("A", TYPEU, LIST)), ("List.cons", pi("A", TYPEU, pi("h", A, pi("t", LIST, LIST))))],
            params=1, levels=True, rec=True)
    recursor(f)
    beq = lambda a: app(cl("BEq", U), a)
    f.block("BEq", pi("A", TYPEU, TYPEU), [("BEq.mk", pi("A", TYPEU, pi("f", pi("a", A, pi("b", A, BOOL)), beq(A))))], params=1, levels=True, one=True)
    f.block("Inhabited", pi("A", SORTU, ("sort", 5)), [("Inhabited.mk", pi("A", SORTU, pi("a", A, app(cl("Inhabited", U), A))))],
            params=1, levels=True, one=True)
    f.define("BEq.beq", pi("A", TYPEU, pi("e", beq(A), pi("a", A, pi("b", A, BOOL)))), lam("A", TYPEU, lam("e", beq(A), proj(0, v("e"), "BEq"))), levels=True)
    f.define("Bool.or", pi("x", BOOL, pi("y", BOOL, BOOL)), lam("x", BOOL, lam("y", BOOL, app(
        cl("Bool.rec", 1), lam("k", BOOL, BOOL), v("y"), c("Bool.true"), v("x")))))
    to = lambda t: lam("k", NAT, t)
    f.define("Nat.add", pi("n", NAT, pi("m", NAT, NAT)), lam("n", NAT, lam("m", NAT, app(
        cl("Nat.rec", 1), to(NAT), v("n"), lam("k", NAT, lam("r", NAT, app(c("Nat.succ"), v("r")))), v("m")))))
    test = pi("m", NAT, BOOL)
    f.define("Nat.beq", pi("n", NAT, test), lam("n", NAT, app(
        cl("Nat.rec", 1), to(test),
        lam("m", NAT, app(cl("Nat.rec", 1), to(BOOL), c("Bool.true"), lam("k", NAT, lam("r", BOOL, c("Bool.false"))), v("m"))),
        lam("j", NAT, lam("s", test, lam("m", NAT, app(
            cl("Nat.rec", 1), to(BOOL), c("Bool.false"), lam("k", NAT, lam("r", BOOL, app(v("s"), v("k")))), v("m"))))), v("n"))))
    nil, cons = app(cl("List.nil", U), A), lambda h, t: app(cl("List.cons", U), A, h, t)

    def by_list(ty, level, at_nil, at_cons):
        """By recursion on l: at_cons is about h, t, and r for t."""
        return app(cl("List.rec", level, U), A, lam("k", LIST, ty), at_nil, lam("h", A, lam("t", LIST, lam("r", ty, at_cons))), v("l"))

    def by_number(ty, at_zero, at_succ):
        """By cases on i: at_succ is about j."""
        return lam("i", NAT, app(cl("Nat.rec", UP), to(ty), at_zero, lam("j", NAT, lam("s", ty, at_succ)), v("i")))

    on = lambda rest: pi("A", TYPEU, pi("l", LIST, rest))
    f.define("List.length", on(NAT), lam("A", TYPEU, lam("l", LIST, by_list(NAT, 1, c("Nat.zero"), app(c("Nat.succ"), v("r"))))), levels=True)
    f.define("List.concat", on(pi("a", A, LIST)), lam("A", TYPEU, lam("l", LIST, lam("a", A, by_list(
        LIST, UP, cons(v("a"), nil), cons(v("h"), v("r")))))), levels=True)
    f.define("List.set", on(pi("n", NAT, pi("a", A, LIST))), lam("A", TYPEU, lam("l", LIST, lam("n", NAT, lam("a", A, app(by_list(
        pi("i", NAT, LIST), UP, lam("i", NAT, nil), by_number(LIST, cons(v("a"), v("t")), cons(v("h"), app(v("r"), v("j"))))), v("n")))))), levels=True)
    get = lambda default: app(by_list(pi("i", NAT, A), UP, lam("i", NAT, default), by_number(A, v("h"), app(v("r"), v("j")))), v("n"))
    f.define("List.getD", on(pi("n", NAT, pi("a", A, A))), lam("A", TYPEU, lam("l", LIST, lam("n", NAT, lam("a", A, get(v("a")))))), levels=True)
    some = app(cl("Inhabited", UP), A)
    f.define("List.get!Internal", pi("A", TYPEU, pi("e", some, pi("l", LIST, pi("n", NAT, A)))), lam("A", TYPEU, lam("e", some, lam(
        "l", LIST, lam("n", NAT, get(proj(0, v("e"), "Inhabited")))))), levels=True)
    f.define("List.elem", pi("A", TYPEU, pi("e", beq(A), pi("a", A, pi("l", LIST, BOOL)))), lam("A", TYPEU, lam("e", beq(A), lam("a", A, lam(
        "l", LIST, by_list(BOOL, 1, c("Bool.false"), app(c("Bool.or"), app(cl("BEq.beq", U), A, v("e"), v("a"), v("h")), v("r"))))))), levels=True)


# Terms: their type, how they look for Lean, and what they are for given values.
EQUAL = [app(cl("BEq.mk", 0), NAT, c("Nat.beq")),
         app(cl("BEq.mk", 0), NAT, lam("x", NAT, lam("y", NAT, app(c("Bool.or"), app(c("Nat.beq"), v("x"), v("y")), app(c("Nat.beq"), v("y"), ("nat", 1)))))),
         v("e")]
TESTS = [lambda a, b, w: a == b, lambda a, b, w: a == b or b == 1, lambda a, b, w: w["e"][min(a, 6)][min(b, 6)]]
VARIABLES = dict(xs="L", ys="L", n="N", m="N", b="B")
KINDS = {"zero": ("N", ""), "succ": ("N", "N"), "add": ("N", "NN"), "len": ("N", "L"), "getD": ("N", "LNN"), "get!": ("N", "NLN"), "let": ("N", "NN"),
         "pick": ("N", "BNN"), "nil": ("L", ""), "cons": ("L", "NL"), "set": ("L", "LNN"), "concat": ("L", "LN"), "choose": ("L", "BLL"),
         "true": ("B", ""), "false": ("B", ""), "elem": ("B", "NL"), "beq": ("B", "NN"), "or": ("B", "BB")}


def number(n):
    return ("nat", n)


def lean(t):
    k = t[0]
    if k in ("v", "nat"):
        return t
    if k in ("elem", "beq"):
        name, e, a = ("List.elem" if k == "elem" else "BEq.beq"), EQUAL[t[1]], [lean(x) for x in t[2:]]
        return app(cl(name, 0), NAT, e, *a)
    a = [lean(x) for x in t[1:]]
    if k == "let":
        return app(lam("z", NAT, app(c("Nat.add"), v("z"), a[1])), a[0])
    if k in ("pick", "choose"):
        return app(cl("Bool.rec", 1), lam("k", BOOL, NAT if k == "pick" else NATS), a[2], a[1], a[0])
    if k == "get!":
        return app(cl("List.get!Internal", 0), NAT, app(cl("Inhabited.mk", LEVEL1), NAT, a[0]), a[1], a[2])
    if k in ("nil", "cons", "set", "concat", "len", "getD"):
        return app(cl("List." + {"len": "length"}.get(k, k), 0), NAT, *a)
    return app(c({"zero": "Nat.zero", "succ": "Nat.succ", "add": "Nat.add", "true": "Bool.true", "false": "Bool.false", "or": "Bool.or"}[k]), *a)


def value(t, w):
    k = t[0]
    if k == "v":
        return w[t[1]]
    if k == "nat":
        return t[1]
    if k in ("elem", "beq"):
        x, y, test = value(t[2], w), value(t[3], w), TESTS[t[1]]
        return any(test(x, z, w) for z in y) if k == "elem" else test(x, y, w)
    a = [value(x, w) for x in t[1:]]
    if k in ("add", "let"):
        return a[0] + a[1]
    if k in ("pick", "choose"):
        return a[1] if a[0] else a[2]
    if k == "set":
        return a[0][:a[1]] + (a[2],) + a[0][a[1] + 1:] if a[1] < len(a[0]) else a[0]
    if k == "getD":
        return a[0][a[1]] if a[1] < len(a[0]) else a[2]
    if k == "get!":
        return a[1][a[2]] if a[2] < len(a[1]) else a[0]
    return {"zero": lambda: 0, "succ": lambda: a[0] + 1, "len": lambda: len(a[0]), "nil": tuple, "cons": lambda: (a[0],) + a[1],
            "concat": lambda: a[0] + (a[1],), "true": lambda: True, "false": lambda: False, "or": lambda: a[0] or a[1]}[k]()


def kind(t):
    return VARIABLES[t[1]] if t[0] == "v" else "N" if t[0] == "nat" else KINDS[t[0]][0]


def grow(ty, depth, rng):
    if depth <= 0 or rng.random() < .05:
        names = [("v", x) for x, y in VARIABLES.items() if y == ty]
        return rng.choice(names + {"N": [number(rng.randrange(4)), ("zero",)], "L": [("nil",)], "B": [("true",), ("false",)]}[ty])
    weight = {"cons": 9, "set": 5, "concat": 4, "len": 4, "getD": 5, "get!": 4, "elem": 7, "pick": 2, "beq": 2}
    all_kinds = [k for k, (r, _) in KINDS.items() if r == ty]
    k = rng.choices(all_kinds, [weight.get(k, 1) for k in all_kinds])[0]
    parts = tuple(grow(x, depth - 1, rng) for x in KINDS[k][1])
    return (k, rng.randrange(3)) + parts if k in ("elem", "beq") else (k,) + parts


def step(t):
    """One step of computation at the top, or None."""
    k = t[0]
    a = t[2:] if k in ("elem", "beq") else t[1:]
    pred = lambda n: number(n[1] - 1) if n[0] == "nat" and n[1] else n[1] if n[0] == "succ" else None
    is_zero = lambda n: n in (("zero",), number(0))
    if k == "zero":
        return number(0)
    if k == "nat":
        return ("succ", number(t[1] - 1)) if t[1] else ("zero",)
    if k == "succ" and a[0][0] == "nat":
        return number(a[0][1] + 1)
    if k in ("add", "let"):
        return a[0] if is_zero(a[1]) else ("succ", (k, a[0], pred(a[1]))) if pred(a[1]) else None
    if k == "or":
        return {"true": ("true",), "false": a[1]}.get(a[0][0])
    if k in ("pick", "choose"):
        return {"true": a[1], "false": a[2]}.get(a[0][0])
    if k == "beq" and t[1] == 0:
        if is_zero(a[0]) or is_zero(a[1]):
            both = [is_zero(x) or pred(x) for x in a]
            return None if None in both else ("true",) if both == [True, True] else ("false",)
        return (k, 0, pred(a[0]), pred(a[1])) if pred(a[0]) and pred(a[1]) else None
    if k == "beq" and t[1] == 1:
        return ("or", ("beq", 0, a[0], a[1]), ("beq", 0, a[1], number(1)))
    at = {"len": 0, "concat": 0, "set": 0, "getD": 0, "get!": 1, "elem": 1}.get(k)
    if at is None or a[at][0] not in ("nil", "cons"):
        return None
    if a[at][0] == "nil":
        return {"len": ("zero",), "concat": ("cons", a[-1], ("nil",)), "set": ("nil",), "getD": a[-1], "get!": a[0], "elem": ("false",)}[k]
    h, rest = a[at][1:]
    if k == "len":
        return ("succ", ("len", rest))
    if k == "concat":
        return ("cons", h, ("concat", rest, a[1]))
    if k == "elem":
        return ("or", ("beq", t[1], a[0], h), ("elem", t[1], a[0], rest))
    i = a[2] if k == "get!" else a[1]
    if is_zero(i):
        return ("cons", a[2], rest) if k == "set" else h
    if pred(i) is None:
        return None
    return {"set": ("cons", h, ("set", rest, pred(i), a[2])), "getD": ("getD", rest, pred(i), a[2]), "get!": ("get!", a[0], rest, pred(i))}[k]


def slip(t):
    """Steps that are wrong, but not by much."""
    k = t[0]
    a = t[2:] if k in ("elem", "beq") else t[1:]
    right = step(t)
    if not right:
        return []
    if k in ("add", "let", "succ", "nat", "zero"):
        return [("succ", right), a[0] if k in ("add", "let") else ("zero",)]
    if k in ("or", "beq"):
        return [("true",), ("false",)] + ([a[1], a[0]] if k == "or" else [])
    if k in ("pick", "choose"):
        return [x for x in a[1:] if x != right]
    xs = a[{"get!": 1, "elem": 1}.get(k, 0)]
    if xs[0] == "nil":
        return {"len": [("succ", ("zero",))], "concat": [xs], "set": [("cons", a[-1], xs)], "getD": [("zero",)], "get!": [("zero",)], "elem": [("true",)]}[k]
    h, rest = xs[1:]
    if k == "len":
        return [("len", rest), ("succ", ("succ", ("len", rest)))]
    if k == "concat":
        return [("cons", a[1], xs), ("cons", h, ("cons", a[1], rest)), ("cons", h, rest), ("concat", rest, h)]
    if k == "elem":
        test = lambda x, y: ("beq", t[1], x, y)
        return [("or", test(h, a[0]), ("elem", t[1], a[0], rest)), ("elem", t[1], a[0], rest), test(a[0], h), ("or", test(a[0], h), ("elem", t[1], h, rest))]
    i, z = (a[2], a[0]) if k == "get!" else a[1:]
    again = lambda l: ("get!", z, l, i) if k == "get!" else (k, l, i, z)
    wrong = [z, h, again(rest)] if k != "set" else [xs, rest, ("cons", z, rest), ("cons", h, again(rest)), ("cons", h, ("cons", z, rest))]
    return [x for x in wrong if x != right]


def places(t, path=()):
    yield path, t
    for i, x in enumerate(t[1:], 1):
        if isinstance(x, tuple):
            yield from places(x, path + (i,))


def put(t, path, new):
    return new if not path else t[:path[0]] + (put(t[path[0]], path[1:], new),) + t[path[0] + 1:]


def claim(rng, right):
    """Two terms of one type: what a few steps make of a term, all of them right or not."""
    t = grow(rng.choice("NNLLBB"), rng.randrange(2, 6), rng)
    u, steps = t, rng.choice((1, 3, 10, 40))
    wrong = -1 if right else rng.randrange(steps)
    for i in range(steps):
        can = [(p, s) for p, x in places(u) for s in (slip(x) if i == wrong else [step(x)]) if s]
        if can:
            u = put(u, *rng.choice(can))
    if not right and rng.random() < .2:
        p, x = rng.choice(list(places(u)))
        near = [y for _, y in places(t) if kind(y) == kind(x) and y != x]
        u = put(u, p, rng.choice(near) if near and rng.random() < .5 else grow(kind(x), rng.randrange(2), rng))
    return (t, u) if rng.random() < .5 else (u, t)


def holds(t, u, rng):
    for _ in range(60):
        some = lambda: tuple(rng.randrange(4) for _ in range(rng.randrange(5)))
        w = dict(xs=some(), ys=some(), n=rng.randrange(5), m=rng.randrange(5), b=rng.random() < .5,
                 e=[[rng.random() < .3 for _ in range(7)] for _ in range(7)])
        if value(t, w) != value(u, w):
            return False
    return True


def text(claims, called, version):
    f = Numbers(version, called)
    signature(f)
    types = {"N": NAT, "L": NATS, "B": BOOL}
    for i, (t, u) in enumerate(claims):
        ty, x, y = types[kind(t)], lean(t), lean(u)
        said, proof = app(cl("Same", LEVEL1), ty, x, y), app(cl("Same.refl", LEVEL1), ty, x)
        for name, of in [(n, types[k]) for n, k in VARIABLES.items()] + [("e", app(cl("BEq", 0), NAT))]:
            said, proof = pi(name, of, said), lam(name, of, proof)
        f.define("claim%d" % i, said, proof, kind="thm")
    return f.text()


def verdicts(binary, text, folder):
    """The answer, how many records of an accepted file the fast kernel gave up, the answer of the other kernel."""
    path = "%s/%d.ndjson" % (folder, os.getpid())
    with open(path, "w") as f:
        f.write(text)
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    first = subprocess.run([binary, "-v", "-j", "1", path], env=env, capture_output=True, text=True)
    given_up = re.search(r"^fast kernel: \d+ accepted, (\d+) given up", first.stderr, re.M)
    second = subprocess.run([binary, "-j", "1", path], env={**env, "PLU_FAST": "0"}, capture_output=True)
    return first.returncode, given_up and int(given_up[1]), second.returncode


def answer(job):
    """Many right claims in one file, or one that is mostly wrong. Returns what the claims are and the answers."""
    binary, folder, seed = job
    rng = random.Random(seed)
    version = "3.2.0" if seed % 4 < 2 else "3.1.0"
    ask = lambda claims: tuple(verdicts(binary, text(claims, called, version), folder) for called in ({}, PLAIN))
    claims = [claim(rng, True) for _ in range(12)] if seed % 2 else [claim(rng, False)]
    answers = ask(claims)
    if seed % 2 and answers == ((0, 0, 0), (0, 0, 0)):
        return seed, [(x, True, answers) for x in claims]
    return seed, [(x, holds(*x, rng), ask([x])) for x in claims]


def main():
    binary = sys.argv[1]
    jobs, count, first = (int(x) for x in (sys.argv[2:] + ["4", "4000", "0"][len(sys.argv) - 2:]))
    claims = wrong = differ = 0
    seen = {}
    with tempfile.TemporaryDirectory() as folder, Pool(jobs) as pool:
        path = folder + "/signature.ndjson"
        with open(path, "w") as f:
            f.write(text([], {}, "3.2.0"))
        said = subprocess.run([binary, "-v", "-j", "1", path], capture_output=True, text=True).stderr
        line = [x for x in said.splitlines() if x.startswith("prelude:")][0]
        for x in "add beq listElem listLength listConcat listSet listGetD listGet".split():
            if x not in line.replace(";", " ").split():
                raise SystemExit("%s is not computed at once here: %s" % (x, line))
        for seed, found in pool.imap(answer, ((binary, folder, first + i) for i in range(count)), 16):
            for (t, u), true, (short, plain) in found:
                claims += 1
                key = (true, short, plain)
                seen[key] = seen.get(key, 0) + 1
                answers = [x[i] for x in (short, plain) for i in (0, 2)]
                if (0 in answers and not true) or any(x not in (0, 1) for x in answers):
                    wrong += 1
                    print("WRONG, seed %d: %s and %s are %sthe same: %s, by other names %s"
                          % (seed, t, u, "" if true else "not ", short, plain), flush=True)
                elif len(set(answers)) > 1 or short[1] != plain[1]:
                    differ += 1
                    print("differs, seed %d: %s and %s: %s, by other names %s" % (seed, t, u, short, plain), flush=True)
    for (true, short, plain), n in sorted(seen.items(), key=lambda x: -x[1]):
        print("%6d claims that are %s: %s, by other names %s" % (n, "true" if true else "false", short, plain))
    print("%d claims, %d wrong answers, %d times other answers by other names" % (claims, wrong, differ))
    sys.exit(wrong != 0 or differ != 0)


if __name__ == "__main__":
    main()
