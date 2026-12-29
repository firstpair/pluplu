#!/usr/bin/env python3
"""Inductive types with so many constructors, types or nested types that their
numbers no longer fit into 8 bits.

usage: many.py BINARY [LEANCHECKER [COUNT..]]

A type with n constructors, n types that are declared together, and a type whose
constructor has n fields, each the type itself in another structure. What a
recursor makes of the k-th constructor has a type of its own, T_k. So a claim
about it is right for one k only, and each right claim comes with wrong ones
that would pass if some number were cut to 8 bits, or taken from the wrong end.
At last a few recursors that nobody has declared: T.rec_1 is not T.rec_01, and
not T.rec_257 or T.rec_4294967297.

The recursors are stated, as by Lean's exporter, or left out: then PluPlu may
decline a right claim. The optional oracle must support format 3.2 and
--from-export. It gets the files with stated recursors.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading

from left_out import Export, TYPE, app, c, lam, pi, v

WAYS = {"": {}, "both": {"PLU_BOTH": "1"}, "reference": {"PLU_FAST": "0"}, "while reading": {"PLU_COLD": "2", "PLU_CHUNK": "20000"}}
U = ("sort", 2)      # Sort u
FLAGS = dict(hasEta=False, hasLargeElim=True, hasProjections=False, isImpredicative=False, isK=False, isRec=False, isUnsafe=False,
             levelParams=[], numIndices=0, numParams=0, numNested=0)


class File(Export):
    """The types T_0 .. T_(n-1), and an element t_k of each."""

    def __init__(self, n, stated):
        super().__init__()
        self.rows.append({"il": 2, "param": self.name("u")})
        self.rows.append({"il": 3, "succ": 1})
        self.n, self.stated = n, stated
        for k in range(n):
            self.axiom("T%d" % k, TYPE)
            self.axiom("t%d" % k, c("T%d" % k))

    def const(self, name, *levels):
        return self.row("const", dict(name=self.name(name), us=list(levels)))

    def term(self, t, scope=()):
        if t[0] == "at":     # a recursor into Type: level 2
            return self.const(t[1], 3)
        return super().term(t, scope)

    def block(self, types, ctors, recs, **flags):
        """types: names. ctors: (name, of, type, fields). recs: (name, type, motives, minors, rules (ctor, fields, rhs))"""
        names = [self.name(x) for x in types]
        ts, cs, rs = [], [], []
        for x in types:
            ts.append({**FLAGS, **flags, "all": names, "ctors": [self.name(k[0]) for k in ctors if k[1] == x], "name": self.name(x),
                       "type": self.term(TYPE)})
        at = {}
        for x, of, ty, fields in ctors:
            cs.append(dict(cidx=at.get(of, 0), induct=self.name(of), isUnsafe=False, levelParams=[], name=self.name(x), numFields=fields,
                           numParams=0, type=self.term(ty)))
            at[of] = at.get(of, 0) + 1
        for x, ty, motives, minors, rules in recs if self.stated else ():
            rs.append(dict(all=names, isUnsafe=False, k=False, levelParams=[self.name("u")], name=self.name(x), numIndices=0,
                           numMinors=minors, numMotives=motives, numParams=0, type=self.term(ty),
                           rules=[dict(ctor=self.name(k), nfields=f, rhs=self.term(rhs)) for k, f, rhs in rules]))
        self.rows.append({"inductive": {"types": ts, "ctors": cs, "recs": rs}})


def binders(make, bs, body):
    for x, ty in reversed(bs):
        body = make(x, ty, body)
    return body


def places(n, few):
    """The k to ask for, and with each the j that it might be taken for."""
    for k in sorted({1, 256, n - 1} if few else {0, 1, 2, 127, 128, 254, 255, 256, 257, 258, n // 2, n - 2, n - 1}):
        if not 0 <= k < n: continue
        yield k, k
        for j in sorted(({k - 256} if few else {0, 1, k - 1, k + 1, k - 256, k + 256, n - 1 - k, n - 1}) - {k}):
            if 0 <= j < n: yield k, j


def constructors(n, stated):
    f = File(n, stated)
    E = c("E")
    bs = [("M", pi("x", E, U))] + [("m%d" % i, app(v("M"), c("E.c%d" % i))) for i in range(n)]
    f.block(["E"], [("E.c%d" % i, "E", E, 0) for i in range(n)],
            [("E.rec", binders(pi, bs + [("x", E)], app(v("M"), v("x"))), 1, n,
              [("E.c%d" % i, 0, binders(lam, bs, v("m%d" % i))) for i in range(n)])])
    return f, lambda k: app(("at", "E.rec"), lam("x", E, TYPE), *([c("T%d" % i) for i in range(n)] + [c("E.c%d" % k)]))


def together(n, stated):
    f = File(n, stated)
    E = [c("E%d" % i) for i in range(n)]
    bs = [("M%d" % i, pi("x", E[i], U)) for i in range(n)] + [("m%d" % i, app(v("M%d" % i), c("E%d.c" % i))) for i in range(n)]
    f.block(["E%d" % i for i in range(n)], [("E%d.c" % i, "E%d" % i, E[i], 0) for i in range(n)],
            [("E%d.rec" % i, binders(pi, bs + [("x", E[i])], app(v("M%d" % i), v("x"))), n, n,
              [("E%d.c" % i, 0, binders(lam, bs, v("m%d" % i)))]) for i in range(n)])
    return f, lambda k: app(("at", "E%d.rec" % k), *([lam("x", E[i], TYPE) for i in range(n)] + [c("T%d" % i) for i in range(n)] + [c("E%d.c" % k)]))


def nested(n, stated):
    """T.mk : L_1 T -> .. -> L_(n-1) T -> T, where L_i A has one constructor L_i.mk : A -> L_i A."""
    f = File(n, stated)
    T = c("T")
    for i in range(1, n):
        L, A = "L%d" % i, v("A")
        ty, cty = f.term(pi("A", TYPE, TYPE)), f.term(pi("A", TYPE, pi("x", A, app(c(L), A))))
        bs = [("A", TYPE), ("M", pi("x", app(c(L), A), U)), ("m", pi("x", A, app(v("M"), app(c(L + ".mk"), A, v("x")))))]
        rty = f.term(binders(pi, bs + [("x", app(c(L), A))], app(v("M"), v("x"))))
        rhs = f.term(binders(lam, bs + [("x", A)], app(v("m"), v("x"))))
        name, mk, rec = f.name(L), f.name(L + ".mk"), f.name(L + ".rec")
        f.rows.append({"inductive": {
            "types": [{**FLAGS, "all": [name], "ctors": [mk], "name": name, "type": ty, "numParams": 1, "hasEta": True, "hasProjections": True}],
            "ctors": [dict(cidx=0, induct=name, isUnsafe=False, levelParams=[], name=mk, numFields=1, numParams=1, type=cty)],
            "recs": [dict(all=[name], isUnsafe=False, k=False, levelParams=[f.name("u")], name=rec, numIndices=0, numMinors=1, numMotives=1,
                          numParams=1, type=rty, rules=[dict(ctor=mk, nfields=1, rhs=rhs)])] if stated else []}})
    LT = [T] + [app(c("L%d" % i), T) for i in range(1, n)]
    mk = [None] + [app(c("L%d.mk" % i), T) for i in range(1, n)]
    motives = [("M%d" % i, pi("x", LT[i], U)) for i in range(n)]
    fields, ihs = [("x%d" % i, LT[i]) for i in range(1, n)], [("h%d" % i, app(v("M%d" % i), v("x%d" % i))) for i in range(1, n)]
    whole = app(c("T.mk"), *[v(x) for x, _ in fields])
    minors = [("m0", binders(pi, fields + ihs, app(v("M0"), whole)))]
    minors += [("m%d" % i, pi("x", T, pi("h", app(v("M0"), v("x")), app(v("M%d" % i), app(mk[i], v("x")))))) for i in range(1, n)]
    bs = motives + minors
    every = [v(x) for x, _ in bs]
    rec = lambda i, x: app(("rec", "T.rec" if i == 0 else "T.rec_%d" % i), *(every + [x]))
    recs = [("T.rec", binders(pi, bs + [("t", T)], app(v("M0"), v("t"))), n, n,
             [("T.mk", n - 1, binders(lam, bs + fields, app(v("m0"), *([v(x) for x, _ in fields] + [rec(i, v("x%d" % i)) for i in range(1, n)]))))])]
    recs += [("T.rec_%d" % i, binders(pi, bs + [("t", LT[i])], app(v("M%d" % i), v("t"))), n, n,
              [("L%d.mk" % i, 1, binders(lam, bs + [("x", T)], app(v("m%d" % i), v("x"), rec(0, v("x")))))]) for i in range(1, n)]
    old = f.term
    f.term = lambda t, scope=(): f.const(t[1], 2) if t[0] == "rec" else old(t, scope)
    f.block(["T"], [("T.mk", "T", binders(pi, fields, T), n - 1)], recs, isRec=True, numNested=n - 1)
    f.axiom("x", T)
    f.axiom("all", binders(pi, fields, T))
    args = [lam("x", LT[i], TYPE) for i in range(n)]
    args.append(binders(lam, fields + [("h%d" % i, TYPE) for i in range(1, n)], c("T0")))
    args += [lam("x", T, lam("h", TYPE, c("T%d" % i))) for i in range(1, n)]
    def value(k, name=None):
        x = app(c("T.mk"), *[app(mk[i], c("x")) for i in range(1, n)]) if k == 0 else app(mk[k], c("x"))
        return app(("at", name or ("T.rec" if k == 0 else "T.rec_%d" % k)), *(args + [x]))
    return f, value


def main():
    binary = os.path.abspath(sys.argv[1])
    lean = sys.argv[2] if len(sys.argv) > 2 else ""
    counts = [int(x) for x in sys.argv[3:]] or [3, 255, 256, 257, 300]
    runs = wrong = 0
    ways = WAYS
    path = Path(tempfile.mkdtemp()) / "many.ndjson"

    def ask(what, f, right, start, text):
        nonlocal runs, wrong
        path.write_text(text + "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in f.rows[start:]))
        got = {}
        for way, env in ways.items():
            got[way] = subprocess.run([binary, "-j", "4", path], env={**os.environ, **env}, capture_output=True, timeout=300).returncode
        ok = all((g == 0 or g == 2 and not f.stated) if right else g in (1, 2) for g in got.values())
        if lean and f.stated:
            got["Lean"] = subprocess.run([lean, "--silent", "--from-export", path], capture_output=True, timeout=600).returncode
            ok = ok and (got["Lean"] == 0) == right
        runs += len(got)
        wrong += not ok
        if not ok: print("WRONG", what, "right" if right else "wrong", got, flush=True)

    for n in counts:
        for kind in (constructors, together, nested):
            # The time for many nested types grows with their number cubed.
            few = kind is nested and n > 100
            if few and n != 257: continue
            ways = {w: WAYS[w] for w in (("", "reference") if few else WAYS)}
            for stated in (True,) if few else (True, False):
                f, value = kind(n, stated)
                start, text = len(f.rows), f.text()
                saved = dict(f.names), dict(f.terms)
                def claims(pairs):
                    f.names, f.terms = dict(saved[0]), dict(saved[1])
                    del f.rows[start:]
                    for i, (k, j) in enumerate(pairs):
                        f.define("claim%d" % i, value(k), c("t%d" % j))
                pairs = list(places(n, few))
                claims([p for p in pairs if p[0] == p[1]])
                ask("%s %d %s" % (kind.__name__, n, "stated" if stated else "left out"), f, True, start, text)
                for p in [p for p in pairs if p[0] != p[1]]:
                    claims([p])
                    ask("%s %d %s %s" % (kind.__name__, n, "stated" if stated else "left out", p), f, False, start, text)
                if kind is nested:
                    for name in ("T.rec_257", "T.rec_4294967297") if few else ("T.rec_01", "T.rec_%d" % n, "T.rec_257", "T.rec_4294967297",
                                                                               "T.rec_18446744073709551617", "T.rec_0", "T.rec_+1", "T.rec_1 "):
                        claims([])
                        f.define("claim", value(1, name), c("t1"))
                        ask("%s %d %s %s" % (kind.__name__, n, "stated" if stated else "left out", name), f, False, start, text)
            print("%s, %d: %d runs, %d wrong" % (kind.__name__, n, runs, wrong), flush=True)
    os.unlink(path)
    os.rmdir(path.parent)
    print("%d runs, %d wrong" % (runs, wrong))
    return wrong != 0


if __name__ == "__main__":
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)
    out = []
    t = threading.Thread(target=lambda: out.append(main()))
    t.start()
    t.join()
    sys.exit(out[0] if out else 1)
