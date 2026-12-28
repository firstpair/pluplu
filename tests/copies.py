#!/usr/bin/env python3
"""Terms that differ only in which variables they mention.

The reader notices rows that are equal but for a renaming of their variables
that keeps their order, and the fast kernel works such a term out only once.
A row knows which variables it mentions up to a certain number of them, and
beyond that only that there are more. So the variables here lie on both sides
of where that changes.

Every case states P of a term and proves it with p of a term. The two are the
same, or the second mentions other variables or the same ones in another order.
The same shapes come before, with other variables. In half of the cases the
proof has the term as the body of a function that is applied: what the function
keeps of its variables is then unpacked again.

The fast kernel must not give up a right one. It would if it took a term for a
copy that is none, and the exit code would not show that.

Run with python3 tests/copies.py ./pluplu [path/to/leanchecker].
"""
import itertools
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

from left_out import A, Export, P, TYPE, app, c, lam, let, p, pi, v

# Of the innermost binder, which has the number 0: known one by one below 22,
# in a second word below 53, not at all from there on.
EDGES = (0, 1, 20, 21, 22, 23, 51, 52, 53, 54, 55, 70)


def g(x, y):
    return app(c("g"), x, y)


SHAPES = {
    "pair": lambda x, y, z: g(x, y),
    "left first": lambda x, y, z: g(g(x, y), z),
    "right first": lambda x, y, z: g(x, g(y, z)),
    "both sides": lambda x, y, z: g(g(x, y), g(y, z)),
    "under a binder": lambda x, y, z: app(c("h"), lam("b", A, g(g(v("b"), x), g(y, z)))),
    "under two": lambda x, y, z: app(c("h"), lam("b", A, app(c("h"), lam("d", A, g(g(x, v("d")), g(v("b"), g(y, z))))))),
    "in a let": lambda x, y, z: let("b", A, x, g(g(v("b"), y), z)),
    "in a let's value": lambda x, y, z: app(c("h"), lam("b", A, let("d", A, g(x, y), g(g(v("d"), v("b")), z)))),
    "in a domain": lambda x, y, z: app(lam("q", P(g(x, y)), z), p(g(x, y))),
}


def statement(n, term):
    ty = P(term)
    for i in range(n):
        ty = pi(f"x{i}", A, ty)
    return ty


def proof(n, term, applied):
    t = p(app(lam("a", A, term), v("x0")) if applied else term)
    for i in range(n):
        t = lam(f"x{i}", A, t)
    return t


# Which of the three count for the value of the term.
COUNT = {"pair": (0, 1), "in a domain": (2,)}


def start(rnd, shape):
    """The same shape before with all orders of three variables, equal ones too: first copies for what comes."""
    e = Export()
    e.axiom("A", TYPE)
    e.axiom("g", pi("x", A, pi("y", A, A)))
    e.axiom("h", pi("f", pi("x", A, A), A))
    e.axiom("P", pi("x", A, ("sort", 0)))
    e.axiom("p", pi("x", A, P(v("x"))))
    warm = list(itertools.product((0, 1, 2), repeat=3))
    rnd.shuffle(warm)
    for k, order in enumerate(warm):
        some = sorted(rnd.sample(EDGES, 3))
        t = shape(*(v(f"x{some[i]}") for i in order))
        e.define(f"warm{k}", statement(some[2] + 1, t), proof(some[2] + 1, t, k % 2))
    return e


def cases():
    rnd = random.Random(1)
    for label, shape, applied in [(q, f, on) for q, f in SHAPES.items() for on in (False, True)]:
        count = COUNT.get(label, (0, 1, 2))
        if applied:
            label += ", applied"
        good = start(rnd, shape)
        for k, triple in enumerate(rnd.sample(list(itertools.product(EDGES, repeat=3)), 400)):
            t, n = shape(*(v(f"x{i}") for i in triple)), max(triple) + 1
            good.define(f"good{k}", statement(n, t), proof(n, t, applied))
        yield label + ", many of them", good.text(), True
        for _ in range(25):
            right = [rnd.choice(EDGES) for _ in range(3)]
            n = max(right) + 1
            while True:
                wrong = list(right)
                x, y = rnd.sample((0, 1, 2), 2)
                how = rnd.randrange(3)
                if how == 0:     # two change places
                    wrong[x], wrong[y] = wrong[y], wrong[x]
                elif how == 1:   # one is the same as another
                    wrong[x] = wrong[y]
                else:            # one is its neighbour, or any other
                    wrong[x] = rnd.choice([wrong[x] - 1, wrong[x] + 1, rnd.randrange(n)])
                if 0 <= wrong[x] < n and any(wrong[q] != right[q] for q in count):
                    break
                if n == 1:
                    n = 2
            bad = start(rnd, shape)
            bad.define("test", statement(n, shape(*(v(f"x{q}") for q in right))), proof(n, shape(*(v(f"x{q}") for q in wrong)), applied))
            yield f"{label}, {right} against {wrong}", bad.text(), False


def main():
    binary, oracle = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    n = bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.ndjson"
        for label, text, good in cases():
            path.write_text(text)
            runs = [([binary, "-v", "-j", "1", path], {}), ([binary, "-j", "4", path], {"PLU_BOTH": "1"}),
                    ([binary, "-v", "-j", "4", path], {"PLU_COLD": "2", "PLU_CHUNK": "3000"})]
            if oracle:
                runs.append(([oracle, "--silent", "--from-export", path], {}))
            for cmd, extra in runs:
                q = subprocess.run(cmd, capture_output=True, text=True, env=dict(env, **extra), timeout=120)
                n += 1
                left = re.search(r"^fast kernel: \d+ accepted, (\d+) given up", q.stderr, re.M)
                if q.returncode != int(not good) or (good and "-v" in cmd and (not left or left[1] != "0")):
                    bad += 1
                    print(f"WRONG {label}: {Path(cmd[0]).name} {extra} returned {q.returncode}\n{(q.stdout + q.stderr)[-400:]}")
    print(f"{n} runs, {bad} wrong")
    sys.exit(bad != 0)


if __name__ == "__main__":
    main()
