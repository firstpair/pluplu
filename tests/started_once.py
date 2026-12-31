#!/usr/bin/env python3
"""A small file starts its other threads once, however often a record asks.

In a file with few rows the first worker begins alone and starts the others
when a record turns out to be long. A record can find that out more than once:

  - the reference kernel each time its terms become many, and it begins anew
    with each block of a record that holds two;
  - the fast kernel when its first try is long, and then the reference kernel
    when the fast one has given up.

Started twice, two threads share one worker's kernels, and valid files were
rejected, declined or ended in a crash (version a7bdd7e and before).

  tests/started_once.py BINARY [RUNS] [LEANCHECKER]

Each file is valid. It is checked with one thread, and RUNS times (30) with 2, 4
and 8 threads, plainly and with -v: the answer has to be "accepted" every time.
With LEANCHECKER (of Lean 4.38) Lean is asked about each file as well.
"""
import json
import os
import subprocess
import sys
import tempfile


class Export:
    def __init__(self):
        self.out = [{"meta": {"format": {"version": "3.2.0"}}}, {"il": 1, "succ": 0}]
        self.names = {}
        self.nexpr = 0
        self.type1 = self.expr("sort", 1)

    def name(self, s):
        if s == "":
            return 0
        if s not in self.names:
            pre, _, last = s.rpartition(".")
            p = self.name(pre)
            self.names[s] = len(self.names) + 1
            self.out.append({"in": self.names[s], "str": {"pre": p, "str": last}})
        return self.names[s]

    def expr(self, kind, data):
        self.out.append({"ie": self.nexpr, kind: data})
        self.nexpr += 1
        return self.nexpr - 1

    def const(self, n):
        return self.expr("const", {"name": n, "us": []})

    def enum(self, tname, k):
        """An enumeration with k constructors: its type, constructors, and the constant."""
        t = self.name(tname)
        tc = self.const(t)
        cn = [self.name("%s.c%d" % (tname, j)) for j in range(k)]
        ty = dict(name=t, type=self.type1, levelParams=[], numParams=0, numIndices=0, numNested=0, isRec=False,
                  isUnsafe=False, isImpredicative=False, isK=False, hasProjections=False, hasEta=False,
                  hasLargeElim=True, all=[t], ctors=cn)
        cs = [dict(name=c, type=tc, levelParams=[], numParams=0, numFields=0, cidx=j, induct=t, isUnsafe=False)
              for j, c in enumerate(cn)]
        return ty, cs, tc, cn

    def block(self, *enums):
        self.out.append({"inductive": {"types": [e[0] for e in enums], "ctors": sum((e[1] for e in enums), []),
                                       "recs": []}})

    def define(self, s, ty, val):
        n = self.name(s)
        self.out.append({"def": dict(name=n, type=ty, value=val, all=[n], hints="abbrev", levelParams=[],
                                     safety="safe")})
        return n

    def text(self):
        return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.out)


def blocks(first, n, m, k):
    """A first record with `first` enumerations of n constructors, then m enumerations of k:
    work for the other threads, which only the reference kernel checks."""
    e = Export()
    e.block(*[e.enum("AB"[i], n) for i in range(first)])
    for i in range(m):
        e.block(e.enum("E%d" % i, k))
    return e.text()


def long_definition(n, m, k):
    """inductive A | c0 | c1;  def P : A -> Type := fun _ => A;  def g : (x : A) -> P x := fun x => x;
    def long : A := g (g (... (g A.c0))) with n applications, each of a new type; then m enumerations."""
    e = Export()
    a = e.enum("A", 2)
    e.block(a)
    x = e.name("x")
    pi = lambda body: e.expr("forallE", {"name": x, "binderInfo": "default", "type": a[2], "body": body})
    lam = lambda body: e.expr("lam", {"name": x, "binderInfo": "default", "type": a[2], "body": body})
    p = e.const(e.define("P", pi(e.type1), lam(a[2])))
    b0 = e.expr("bvar", 0)
    g = e.const(e.define("g", pi(e.expr("app", {"fn": p, "arg": b0})), lam(b0)))
    v = e.const(a[3][0])
    for _ in range(n):
        v = e.expr("app", {"fn": g, "arg": v})
    e.define("long", a[2], v)
    for i in range(m):
        e.block(e.enum("E%d" % i, k))
    return e.text()


def main():
    binary = sys.argv[1]
    runs = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] else 30
    lean = sys.argv[3] if len(sys.argv) > 3 else None
    # name, text, settings: PLU_STEPS makes the fast kernel give up on the long definition
    cases = [("two blocks in the first record", blocks(2, 150, 2200, 3), {}),
             ("two blocks, fewer records after them", blocks(2, 150, 700, 3), {}),
             ("one block in the first record", blocks(1, 150, 2200, 3), {}),
             ("a long definition that the fast kernel gives up on", long_definition(7000, 1100, 3),
              {"PLU_STEPS": "20000"}),
             ("a long definition", long_definition(7000, 1100, 3), {})]
    bad = 0
    with tempfile.TemporaryDirectory() as d:
        for i, (what, text, env) in enumerate(cases):
            path = os.path.join(d, "f%d.ndjson" % i)
            with open(path, "w") as f:
                f.write(text)
            assert text.count('{"ie":') < 8192, what   # or the first worker is never alone
            e = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
            e.update(env)
            if lean:
                r = subprocess.run([lean, "--from-export", path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                if r.returncode != 0:
                    bad += 1
                    print("WRONG: %s: Lean answers %d" % (what, r.returncode))
            for args, n in [(["-j", "1"], 1)] + [(v + ["-j", str(j)], runs) for v in ([], ["-v"]) for j in (2, 4, 8)]:
                codes = {}
                for _ in range(n):
                    c = subprocess.run([binary] + args + [path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                       env=e, timeout=300).returncode
                    codes[c] = codes.get(c, 0) + 1
                if set(codes) != {0}:
                    bad += 1
                    print("WRONG: %s, %s: %s" % (what, " ".join(args),
                                                 ", ".join("%d times exit %d" % (k, c) for c, k in sorted(codes.items()))))
    print("%d files, each %d times with 2, 4 and 8 threads, with and without -v: %s"
          % (len(cases), runs, "all accepted" if not bad else "%d series WRONG" % bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
