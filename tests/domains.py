#!/usr/bin/env python3
"""The type of an argument beside the domain of a function, equal or different in one place.

usage: domains.py BINARY [COUNT [JOBS [SEED [LEANCHECKER]]]]

COUNT: so many files, half of them with twelve right claims, half with one that is
mostly wrong. LEANCHECKER (of Lean 4.38) also judges every tenth file.

When the type of an argument is known, the fast kernel does not evaluate the
domain at once. It goes through the domain's row and the known value side by
side. So here are random types made of constants and variables that nothing can
unfold: two of them are equal by definition if and only if they are the same
after beta and eta. One is the type of an argument, the other the domain it is
put to, or the binder of a function beside that of its type. They differ, if they
do, in one place: a head, a universe level, a variable, or the number of
arguments. The constant d takes two or four arguments and gives a type in either
case, so that d a t and d b f a t have the same head and end alike.
"""
from multiprocessing import Pool
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import app, c, lam, pi, v
from lookalikes import File, TYPE, cl, put
from renamed import verdicts

B, TWO, THREE = c("B"), ("sort", 2), 6
KINDS = {"Ty": TYPE, "TT": pi("_", TYPE, TYPE), "BT": pi("_", B, TYPE), "B": B}


def signature(f):
    f.rows.append({"il": THREE, "succ": 2})
    f.block("B", TYPE, [("B.t", B), ("B.f", B)])
    f.axiom("T", TYPE)
    for x in "FG":
        f.axiom(x, KINDS["TT"])
    for x in "PQ":
        f.axiom(x, pi("_", TYPE, KINDS["TT"]))
    for x in "NM":
        f.axiom(x, KINDS["BT"])
    f.axiom("H", pi("_", KINDS["TT"], TYPE))
    f.axiom("J", pi("_", KINDS["BT"], TYPE))
    f.axiom("Z", KINDS["TT"], levels=True)
    f.define("El", pi("b", B, TWO), lam("b", B, app(cl("B.rec", THREE), lam("_", B, TWO), TYPE, pi("_", TYPE, KINDS["BT"]), v("b"))))
    f.axiom("d", pi("a", TYPE, pi("b", B, app(c("El"), v("b")))))


class Terms:
    """Random terms of the four kinds. No two binders have the same name."""

    def __init__(self, rng):
        self.rng, self.n = rng, 0

    def fresh(self):
        self.n += 1
        return "z%d" % self.n

    def make(self, kind, scope, depth):
        rng, sub = self.rng, lambda k, more=(): self.make(k, scope + list(more), depth - 1)
        known = [v(x) for x, k in scope if k == kind]
        if known and rng.random() < (0.35 if depth else 0.8):
            return rng.choice(known)
        if kind == "B":
            return c(rng.choice(["B.t", "B.f"]))
        if depth <= 0:
            return {"Ty": rng.choice([c("T"), app(c("d"), c("T"), c("B.t"))]), "TT": c(rng.choice("FG")), "BT": c(rng.choice("NM"))}[kind]
        level = lambda: cl("Z", rng.randrange(2))
        z = self.fresh()
        if kind == "TT":
            return rng.choice([lambda: c(rng.choice("FG")), level, lambda: app(c(rng.choice("PQ")), sub("Ty")),
                               lambda: lam(z, TYPE, sub("Ty", [(z, "Ty")]))])()
        if kind == "BT":
            return rng.choice([lambda: c(rng.choice("NM")), lambda: app(c("d"), sub("Ty"), c("B.f"), sub("Ty")),
                               lambda: lam(z, B, sub("Ty", [(z, "B")]))])()
        of = [v(x) for x, k in scope if k == "TT"], [v(x) for x, k in scope if k == "BT"]
        return rng.choice([
            lambda: app(c(rng.choice("FG")), sub("Ty")), lambda: app(c(rng.choice("PQ")), sub("Ty"), sub("Ty")),
            lambda: app(c(rng.choice("PQ")), sub("Ty"), sub("Ty")), lambda: app(level(), sub("Ty")),
            lambda: app(c(rng.choice("NM")), sub("B")), lambda: app(c("H"), sub("TT")), lambda: app(c("J"), sub("BT")),
            lambda: app(c("d"), sub("Ty"), c("B.f"), sub("Ty"), sub("B")), lambda: app(c("d"), sub("Ty"), c("B.t")),
            lambda: app(rng.choice(of[0] or [c("F")]), sub("Ty")), lambda: app(rng.choice(of[1] or [c("N")]), sub("B")),
            lambda: pi(z, sub("Ty"), sub("Ty")), lambda: pi(z, B, sub("Ty", [(z, "B")]))])()


def normal(t):
    """Beta and eta. A variable stands for a variable's place only, so nothing is captured."""
    if t[0] == "app":
        f, a = normal(t[1]), normal(t[2])
        return normal(put(f[3], {f[1]: a})) if f[0] == "lam" else ("app", f, a)
    if t[0] in ("lam", "forallE"):
        ty, body = normal(t[2]), normal(t[3])
        if t[0] == "lam" and body[0] == "app" and body[2] == v(t[1]) and not reads(body[1], t[1]):
            return body[1]
        return (t[0], t[1], ty, body)
    return t


def reads(t, x):
    return t == v(x) if t[0] == "v" else any(reads(s, x) for s in t[1:] if isinstance(s, tuple) and s and isinstance(s[0], str))


def nameless(t, scope=()):
    if t[0] == "v":
        return scope.index(t[1]) if t[1] in scope else t
    if t[0] in ("lam", "forallE"):
        return (t[0], nameless(t[2], scope), nameless(t[3], (t[1],) + scope))
    return ("app", nameless(t[1], scope), nameless(t[2], scope)) if t[0] == "app" else t


def places(t, scope, kind="Ty"):
    """Every part that is of one of the four kinds, with what is in scope there and how to replace it."""
    yield t, scope, kind, lambda s: s
    if t[0] == "lam":
        k = "Ty" if t[2] == TYPE else "B"
        for s, at, of, back in places(t[3], scope + [(t[1], k)]):
            yield s, at, of, lambda x, back=back: ("lam", t[1], t[2], back(x))
    elif t[0] == "forallE":
        if t[2] != B:
            for s, at, of, back in places(t[2], scope):
                yield s, at, of, lambda x, back=back: ("forallE", t[1], back(x), t[3])
        for s, at, of, back in places(t[3], scope + ([(t[1], "B")] if t[2] == B else [])):
            yield s, at, of, lambda x, back=back: ("forallE", t[1], t[2], back(x))
    elif t[0] == "app":
        head, args = t, []
        while head[0] == "app":
            head, args = head[1], [head[2]] + args
        takes = {"H": ["TT"], "J": ["BT"], "N": ["B"], "M": ["B"], "d": ["Ty", None, "Ty", "B"]}.get(head[1], ["Ty", "Ty"])
        if head[0] == "v":
            takes = ["B" if dict(scope)[head[1]] == "BT" else "Ty"]
        for i, a in enumerate(args):
            if takes[i]:
                for s, at, of, back in places(a, scope, takes[i]):
                    yield s, at, of, lambda x, back=back, i=i: app(head, *args[:i], back(x), *args[i + 1:])


def over(kind, scope, t):
    for x, k in reversed(scope):
        t = (kind, x, KINDS[k], t)
    return t


def claim(rng, right):
    """What a file claims, and whether it is so."""
    g = Terms(rng)
    some = lambda x, most: [(x + str(i), rng.choice(["Ty", "Ty", "TT", "BT", "B"])) for i in range(rng.randint(1, most))]
    mine, its = some("a", rng.choice([3, 6, 12, 70])), some("x", rng.choice([3, 6, 12]))
    dom = g.make("Ty", its, rng.randint(1, 4))
    given = [g.make(k, mine, rng.choice([0, 0, 0, 1, 2])) for _, k in its]
    want = put(dom, {x: a for (x, _), a in zip(its, given)})
    have = normal(want)
    if right:
        have = rng.choice([have, want])
    else:
        t, scope, kind, back = rng.choice(list(places(have, mine)))
        head, args = t, []
        while head[0] == "app":
            head, args = head[1], [head[2]] + args
        n = len(args)
        if head == c("d") and n in (2, 4) and rng.random() < 0.7:   # the same end, but two arguments more or less
            other = app(head, g.make("Ty", scope, 1), c("B.f"), *args) if n == 2 else app(head, args[2], c("B.t"))
        elif n and head[0] != "v" and rng.random() < 0.6:   # another head, the same arguments
            for h in ("FG", "PQ", "NM"):
                if head[1] in h:
                    head = c(h[1 - h.index(head[1])])
            other = put_head(t, cl("Z", 1 - head[2][0]) if head[0] == "cl" else head)
        else:
            other = g.make(kind, scope, rng.randint(0, 2))
        have = back(other)
    return (mine, its, dom, given, have, want, rng.randrange(3)), nameless(normal(have)) == nameless(normal(want))


def put_head(t, h):
    return ("app", put_head(t[1], h), t[2]) if t[0] == "app" else h


def state(f, i, what):
    mine, its, dom, given, have, want, way = what
    if way == 2:   # a function beside its type
        f.define("use%d" % i, over("forallE", mine, pi("y", want, B)), over("lam", mine, lam("y", have, c("B.t"))))
        return
    f.axiom("f%d" % i, over("forallE", its, pi("y", dom, B)))
    if way:        # the argument is a variable
        f.define("use%d" % i, over("forallE", mine, pi("y", have, B)), over("lam", mine, lam("y", have, app(c("f%d" % i), *given, v("y")))))
    else:          # it is an application, whose type has to be worked out
        f.axiom("m%d" % i, over("forallE", mine, have))
        f.define("use%d" % i, over("forallE", mine, B), over("lam", mine, app(c("f%d" % i), *given, app(c("m%d" % i), *(v(x) for x, _ in mine)))))


def text(claims, version):
    f = File(version, {})
    signature(f)
    for i, what in enumerate(claims):
        state(f, i, what)
    return f.text()


def answer(job):
    binary, folder, seed, lean = job
    rng = random.Random(seed)
    version = "3.2.0" if seed % 4 < 2 else "3.1.0"
    claims = [claim(rng, True) for _ in range(12)] if seed % 2 else [claim(rng, False)]
    right, said = all(x for _, x in claims), text([x for x, _ in claims], version)
    got = verdicts(binary, said, folder, 20)
    bad = [x for x in got if x != (0 if right else 1)]
    if lean and seed % 10 < 2 and version == "3.2.0":
        path = "%s/lean%d.ndjson" % (folder, os.getpid())
        with open(path, "w") as f:
            f.write(said)
        code = subprocess.run([lean, "--silent", "--from-export", path], capture_output=True).returncode
        if (code == 0) != right:
            return seed, right, ["Lean %d" % code], True
        return seed, right, bad, True
    return seed, right, bad, False


def main():
    binary = os.path.abspath(sys.argv[1])
    count, jobs, first = (int(x) for x in (sys.argv[2:5] + ["2000", "4", "0"][len(sys.argv[2:5]):]))
    lean = sys.argv[5] if len(sys.argv) > 5 else None
    wrong = true = asked = 0
    with tempfile.TemporaryDirectory() as folder, Pool(jobs) as pool:
        for seed, right, bad, by_lean in pool.imap(answer, ((binary, folder, first + i, lean) for i in range(count)), 16):
            true, asked = true + right, asked + by_lean
            if bad:
                wrong += 1
                print("WRONG, seed %d, %s: %s" % (seed, "right" if right else "a wrong claim", bad), flush=True)
    print("%d files, %d of them right%s: %d wrong" % (count, true, ", %d also put to Lean" % asked if lean else "", wrong))
    sys.exit(wrong != 0)


if __name__ == "__main__":
    main()
