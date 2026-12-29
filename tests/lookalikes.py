#!/usr/bin/env python3
"""What a file says does not depend on how its constants are called.

usage: lookalikes.py BINARY [JOBS [STEP]]

Both kernels treat some constants specially, and know them by their names. But a
file may declare anything by these names. So here is a small signature: a type
of numbers, one of two values, lists, a structure, types and constants with
universe levels, functions that are defined and functions that are not. And two
closed terms of one type after the other, with the claim that they are equal by
definition. With neutral names the answer is plain. Then one of the constants
gets a built-in name, or a type and its constructors those of a built-in type,
and nothing may change: no claim that was wrong becomes right, and none that was
right becomes wrong. But Lean refuses inductive types that name something below
_nested, whatever that is. And in format 3.1 it refuses files in which anything
else is called Quot.mk, Quot.lift or Quot.ind. So does PluPlu.

STEP: take only every so many-th file.
"""
from multiprocessing import Pool
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import Export, app, c, lam, pi, proj, v
from renamed import SPECIAL, verdicts

PROP, TYPE, KIND, SORTU, TYPEU = ("sort", 0), ("sort", 1), ("sort", 2), ("sort", 3), ("sort", 4)
LEVEL0, LEVEL1, LEVEL2, U, V = 0, 1, 2, 3, 5


def cl(name, *levels):
    return ("cl", name, levels)


def put(t, env):
    """t with other terms for some of its variables."""
    if t[0] == "v":
        return env.get(t[1], t)
    if t[0] in ("lam", "forallE"):
        return (t[0], t[1], put(t[2], env), put(t[3], {x: y for x, y in env.items() if x != t[1]}))
    return ("app", put(t[1], env), put(t[2], env)) if t[0] == "app" else t


def peel(t, x, n=None):
    """The first n binders or all, now called x0, x1, ..., and what they are before."""
    out = []
    while t[0] == "forallE" and len(out) != n:
        y = x + str(len(out))
        out.append((y, t[2]))
        t = put(t[3], {t[1]: v(y)})
    return out, t


def spine(t):
    args = []
    while t[0] == "app":
        t, args = t[1], [t[2]] + args
    return t[1], args


def over(binders, kind, t):
    for x, ty in reversed(binders):
        t = (kind, x, ty, t)
    return t


def recursor(name, ty, ctors, params, levels, large):
    """Its type, and for each constructor how many fields it has and what the recursor makes of it."""
    own = (U,) if levels else ()
    to = (V if levels else U,) if large else ()
    names = lambda binders: [v(x) for x, _ in binders]
    ps, rest = peel(ty, "p", params)
    ix, _ = peel(rest, "i")
    itself = app(cl(name, *own), *names(ps + ix))
    head = ps + [("M", over(ix + [("t", itself)], "forallE", ("sort", to[0]) if large else PROP))]
    made = []
    for j, (ctor, t) in enumerate(ctors):
        fs, result = peel(peel(t, "p", params)[1], "f")
        again = [(x, spine(ft)[1][params:]) for x, ft in fs if spine(ft)[0] == name]
        head.append(("m%d" % j, over(fs + [("h" + x, app(v("M"), *ix_, v(x))) for x, ix_ in again], "forallE",
                                     app(v("M"), *spine(result)[1][params:], app(cl(ctor, *own), *names(ps + fs))))))
        made.append((j, fs, again))
    rec = app(cl(name + ".rec", *to, *own), *names(head))
    rules = [(len(fs), over(head + fs, "lam", app(v("m%d" % j), *names(fs), *(app(rec, *ix_, v(x)) for x, ix_ in again))))
             for j, fs, again in made]
    return over(head + ix + [("t", itself)], "forallE", app(v("M"), *names(ix), v("t"))), rules


class File(Export):
    def __init__(self, version, called, stated=True):
        """stated: with the recursors, or they are left to the checker."""
        super().__init__()
        self.rows[0]["meta"]["format"]["version"] = version
        self.new, self.called, self.stated = version >= "3.2", called, stated
        self.rows += [{"il": 2, "succ": 1}, {"il": 3, "param": self.name("u")}, {"il": 4, "succ": 3}, {"il": 5, "param": self.name("u_1")}]

    def real(self, s):
        """The name of a constant or of what is below it."""
        first, dot, rest = s.partition(".")
        return self.called.get(s) or self.called.get(first, first) + dot + rest

    def term(self, t, scope=()):
        if t[0] == "c":
            return self.row("const", dict(name=self.name(self.real(t[1])), us=[]))
        if t[0] == "cl":
            return self.row("const", dict(name=self.name(self.real(t[1])), us=list(t[2])))
        if t[0] == "proj":
            return self.row("proj", dict(typeName=self.name(self.real(t[3])), idx=t[1], struct=self.term(t[2], scope)))
        return super().term(t, scope)

    def lps(self, levels):
        return [self.name("u")] if levels else []

    def axiom(self, name, ty, levels=False):
        ty = self.term(ty)
        self.rows.append({"axiom": dict(name=self.name(self.real(name)), type=ty, levelParams=self.lps(levels), isUnsafe=False)})

    def define(self, name, ty, value, levels=False, kind="def"):
        ty, value, n = self.term(ty), self.term(value), self.name(self.real(name))
        d = dict(name=n, type=ty, value=value, all=[n], levelParams=self.lps(levels))
        if kind == "def":
            d.update(hints="abbrev", safety="safe")
        self.rows.append({kind: d})

    def block(self, name, ty, ctors, params=0, indices=0, levels=False, large=True, k=False, one=False, rec=False):
        """An inductive type."""
        def fields(t):
            n = 0
            while t[0] == "forallE":
                t, n = t[3], n + 1
            return n - params
        n, lps = self.name(self.real(name)), self.lps(levels)
        base = dict(isUnsafe=False, numParams=params, levelParams=lps)
        more = dict(hasEta=one and not rec, hasLargeElim=large, hasProjections=one, isImpredicative=False, isK=k) \
            if self.new else dict(isReflexive=False)
        types = [dict(base, all=[n], ctors=[self.name(self.real(x)) for x, _ in ctors], isRec=rec, name=n,
                      numIndices=indices, numNested=0, type=self.term(ty), **more)]
        made = [dict(base, cidx=i, induct=n, name=self.name(self.real(x)), numFields=fields(t), type=self.term(t))
                for i, (x, t) in enumerate(ctors)]
        recs = []
        if self.stated:
            rec, rules = recursor(name, ty, ctors, params, levels, large)
            if self.new and not large:
                rules = []     # Lean 4.38 makes none for a recursor that proves only propositions
            to = [self.name("u_1" if levels else "u")] if large else []
            recs = [dict(all=[n], isUnsafe=False, k=k, levelParams=to + lps, name=self.name(self.real(name + ".rec")), numIndices=indices,
                         numMinors=len(ctors), numMotives=1, numParams=params, type=self.term(rec),
                         rules=[dict(ctor=self.name(self.real(x)), nfields=m, rhs=self.term(r)) for (x, _), (m, r) in zip(ctors, rules)])]
        self.rows.append({"inductive": {"types": types, "ctors": made, "recs": recs}})


N, B, S, L = c("N"), c("B"), c("S"), c("L")
z, one = c("N.z"), app(c("N.s"), c("N.z"))
two = app(c("N.s"), one)


def everything(f):
    # the claims are made with this one: Same a b, and its proof that a is a
    a_a = lambda x, y: app(cl("Same", U), v("A"), x, y)
    f.block("Same", pi("A", SORTU, pi("a", v("A"), pi("b", v("A"), PROP))),
            [("Same.refl", pi("A", SORTU, pi("a", v("A"), a_a(v("a"), v("a")))))], params=2, indices=1, levels=True, k=True)
    f.block("N", TYPE, [("N.z", N), ("N.s", pi("n", N, N))], rec=True)
    f.block("B", TYPE, [("B.t", B), ("B.f", B)])
    f.block("L", pi("A", TYPE, TYPE), [("L.nil", pi("A", TYPE, app(L, v("A")))), ("L.cons", pi("A", TYPE, pi(
        "x", v("A"), pi("l", app(L, v("A")), app(L, v("A"))))))], params=1, rec=True)
    f.block("S", TYPE, [("S.mk", pi("x", N, pi("y", N, S)))], one=True)
    f.block("One", TYPE, [("One.it", c("One"))], one=True)
    f.block("E", TYPE, [("E.a", cl("E", U)), ("E.b", cl("E", U))], levels=True)
    # {0} is true and {1} is not: that two elements of a type always have the same properties
    alike = pi("A", SORTU, pi("M", pi("a", v("A"), PROP), pi("x", v("A"), pi("y", v("A"), pi(
        "h", app(v("M"), v("x")), app(v("M"), v("y")))))))
    f.block("W", PROP, [("W.w", pi("h", alike, cl("W", U)))], levels=True, large=not f.new)
    f.block("Q", pi("n", N, PROP), [("Q.here", app(c("Q"), z))], indices=1, k=True)
    f.axiom("P", PROP)
    f.axiom("At", pi("n", N, PROP))
    f.axiom("ax", pi("n", N, N))
    f.axiom("bx", pi("n", N, pi("m", N, N)))
    f.axiom("gx", pi("n", N, pi("m", N, B)))
    f.axiom("hx", pi("A", SORTU, SORTU), levels=True)
    f.axiom("kx", pi("A", TYPE, TYPE))
    f.axiom("jx", pi("A", TYPE, pi("a", v("A"), TYPE)))
    f.axiom("vx", TYPE, levels=True)
    f.axiom("sx", S)
    f.axiom("tx", pi("A", TYPE, pi("l", app(L, v("A")), N)))
    f.define("first", pi("n", N, pi("m", N, N)), lam("n", N, lam("m", N, v("n"))))
    f.define("same", pi("A", SORTU, SORTU), lam("A", SORTU, v("A")), levels=True)
    f.define("always", pi("A", TYPE, TYPE), lam("A", TYPE, N))
    f.define("yes", pi("n", N, B), lam("n", N, c("B.t")))
    f.define("no", pi("n", N, pi("m", N, B)), lam("n", N, lam("m", N, c("B.f"))))


def listed(*xs):
    r = app(c("L.nil"), N)
    for x in reversed(xs):
        r = app(c("L.cons"), N, x, r)
    return r


ax, bx, gx, first = c("ax"), c("bx"), c("gx"), c("first")
# (the type, the level of its sort, terms of the type)
GROUPS = [
    (N, LEVEL1, [z, one, two, app(ax, z), app(ax, one), app(bx, z, z), app(bx, z, one), app(bx, one, z), app(bx, one, one),
                 app(first, z, one), app(first, one, z), proj(0, app(c("S.mk"), z, one)), proj(1, c("sx")),
                 app(c("tx"), N, listed(z)), app(c("tx"), N, listed(one))]),
    (B, LEVEL1, [c("B.t"), c("B.f"), app(gx, z, z), app(gx, one, z), app(gx, z, one), app(c("yes"), z), app(c("no"), z, z)]),
    (TYPE, LEVEL2, [N, B, cl("E", LEVEL0), cl("E", LEVEL1), app(L, N), app(L, B), S, c("One"), app(c("kx"), N), app(c("kx"), B),
                    app(cl("hx", LEVEL1), N), app(cl("same", LEVEL1), N), app(c("always"), B), app(c("jx"), N, z),
                    app(c("jx"), N, one), cl("vx", LEVEL0), cl("vx", LEVEL1)]),
    (PROP, LEVEL1, [cl("W", LEVEL0), cl("W", LEVEL1), app(c("At"), z), app(c("At"), one), app(c("Q"), z), app(c("Q"), one), c("P"),
                    app(cl("hx", LEVEL0), c("P")), app(cl("same", LEVEL0), c("P")), app(cl("Same", LEVEL1), N, z, one)]),
    (cl("E", LEVEL1), LEVEL1, [cl("E.a", LEVEL1), cl("E.b", LEVEL1)]),
    (app(L, N), LEVEL1, [listed(), listed(z), listed(one), listed(z, z)]),
    (S, LEVEL1, [app(c("S.mk"), z, z), app(c("S.mk"), z, one), c("sx"), app(c("S.mk"), proj(0, c("sx")), proj(1, c("sx"))),
                 app(c("S.mk"), proj(1, c("sx")), proj(0, c("sx")))]),
    (pi("n", N, N), LEVEL1, [ax, c("N.s"), lam("n", N, v("n")), app(bx, z), lam("n", N, app(bx, v("n"), z)),
                             lam("n", N, app(first, v("n"), z)), lam("n", N, app(ax, v("n")))]),
]
CONSTANTS = """N N.z N.s B B.t B.f L L.nil L.cons S S.mk One One.it E E.a E.b W W.w Q Q.here P At ax bx gx hx kx jx vx sx tx
first same always yes no Same Same.refl""".split()
FAMILIES = [("N N.z N.s", "Nat Nat.zero Nat.succ"), ("N N.z N.s", "Nat Nat.succ Nat.zero"), ("N N.z N.s", "Bool Bool.true Bool.false"),
            ("B B.t B.f", "Bool Bool.true Bool.false"), ("B B.t B.f", "Bool Bool.false Bool.true"), ("B B.t B.f", "Nat Nat.zero Nat.succ"),
            ("E E.a E.b", "Bool Bool.true Bool.false"), ("L L.nil L.cons", "List List.nil List.cons"),
            ("S S.mk", "String String.ofList"), ("S S.mk", "ByteArray ByteArray.mk"), ("One One.it", "String String.mk"),
            ("Q Q.here", "Eq Eq.refl"), ("Same Same.refl", "Eq Eq.refl"), ("W W.w", "Eq Eq.refl"), ("W W.w", "Bool Bool.true"),
            ("L L.nil L.cons tx", "List List.nil List.cons List.length"), ("L L.nil", "Quot Quot.mk"),
            ("N N.z N.s ax", "Nat Nat.zero Nat.succ Nat.pred")] + [
    ("N N.z N.s bx", "Nat Nat.zero Nat.succ Nat." + x) for x in
    "add sub mul pow gcd mod div land lor xor shiftLeft shiftRight".split()] + [
    ("N N.z N.s first", "Nat Nat.zero Nat.succ Nat." + x) for x in
    "add sub mul pow gcd mod div land lor xor shiftLeft shiftRight".split()] + [
    ("N N.z N.s B B.t B.f " + g, "Nat Nat.zero Nat.succ Bool Bool.true Bool.false Nat." + x) for g in ("gx", "no") for x in ("beq", "ble")] + [
    ("N N.z N.s B B.t B.f gx", "Nat Nat.zero Nat.succ Bool Bool.false Bool.true Nat." + x) for x in ("beq", "ble")]


def mentions(t):
    if t[0] in ("c", "cl"):
        return {t[1]}
    if t[0] == "proj":
        return mentions(t[2]) | {t[3]}
    return set().union(*(mentions(x) for x in t[1:] if isinstance(x, tuple) and x), set())


def below(name, said):
    return any(x == name or x.startswith(name + ".") or name.startswith(x + ".") for x in said)


def namings():
    yield {}
    for x in CONSTANTS:
        for s in SPECIAL:
            yield {x: s}
    for a, b in FAMILIES:
        yield dict(zip(a.split(), b.split()))


def show(t):
    if t[0] in ("c", "cl"):
        return t[1] + ("" if t[0] == "c" else ".{%s}" % ",".join(map(str, t[2])))
    if t[0] == "app":
        return "(%s %s)" % (show(t[1]), show(t[2]))
    return "(%s)" % " ".join(show(x) if isinstance(x, tuple) and x else str(x) for x in t)


def refusable(version, called):
    names = {File(version, called).real(x) for x in CONSTANTS}
    return any(x.startswith("_nested") for x in names) or (version < "3.2" and bool(names & {"Quot.mk", "Quot.lift", "Quot.ind"}))


def answer(job):
    binary, folder, version, called, i, (ty, l, x, y) = job
    f = File(version, called, stated=i % 8 != 7)
    everything(f)
    f.define("claim", app(cl("Same", l), ty, x, y), app(cl("Same.refl", l), ty, x), kind="thm")
    return version, called, i, verdicts(binary, f.text(), folder, 20)


def main():
    binary = sys.argv[1]
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    claims = [(ty, l, x, y) for ty, l, ts in GROUPS for x in ts for y in ts if x is not y]
    said = [mentions(ty) | mentions(x) | mentions(y) | {"Same"} for ty, _, x, y in claims]
    plain, wrong, refused, runs, seen = {}, 0, 0, 0, {}

    def work():
        at = 0
        for version in ("3.2.0", "3.1.0"):
            for called in namings():
                about = [i for i in range(len(claims)) if not called or any(below(k, said[i]) for k in called)]
                # nearly all of them mention a number: of those not every one
                for i in about[at % (len(about) // 60 + 1)::len(about) // 60 + 1] if called else about:
                    at += 1
                    if not called or at % step == 0:
                        yield binary, folder, version, called, i, claims[i]

    with tempfile.TemporaryDirectory() as folder, Pool(jobs) as pool:
        for version, called, i, r in pool.imap(answer, work(), 32):
            x, y = map(show, claims[i][2:])
            runs += len(r)
            for a in r:
                seen[a] = seen.get(a, 0) + 1
            if not called:
                plain[version, i] = r
                if len(set(r)) != 1 or r[0] not in (0, 1):
                    wrong += 1
                    print("WRONG with neutral names, %s: %s and %s: %s" % (version, x, y, r))
                continue
            for a, b in zip(r, plain[version, i]):
                if a == b or a == 2 or (a == 1 and refusable(version, called)):
                    continue
                if a == 1:
                    refused += 1
                    kind = "refused"
                else:
                    wrong += 1
                    kind = "WRONG"
                print("%s, %s, %s: %s and %s: %s, with neutral names %s"
                      % (kind, version, " ".join("%s=%s" % p for p in called.items()), x, y, r,
                         plain[version, i]), flush=True)
                break
    right = sum(r[0] == 0 for r in plain.values())
    print("%d claims, %d of them right; %d runs, %s: %d wrong, %d right ones refused"
          % (len(plain), right, runs, ", ".join("%d times %s" % (n, a) for a, n in sorted(seen.items(), key=str)), wrong, refused))
    sys.exit(wrong != 0 or refused != 0 or right == 0)


if __name__ == "__main__":
    main()
