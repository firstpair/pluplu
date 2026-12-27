#!/usr/bin/env python3
"""Random universe level pairs in prefix form, for tests/level_oracle.lean.

level_gen.py [COUNT [SEED [DEEP]]], with up to DEEP nested imax: 10 is much for Lean."""
import random, sys
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
DEEP = int(sys.argv[3]) if len(sys.argv) > 3 else 10
NAMES = ["u", "v", "w", "a", "u_1", "u_2", "b.c", "u.1", "u.2", "a.10", "a.9", "b", "b.c.d", "3", "v.x"]

def gen(depth, names):
    r = rng.random()
    if depth <= 0 or r < 0.22:
        return rng.choice(["z"] + ["p" + n for n in names] * 2)
    if r < 0.45:
        return "s " + gen(depth - 1, names)
    if r < 0.75:
        return "m " + gen(depth - 1, names) + " " + gen(depth - 1, names)
    return "i " + gen(depth - 1, names) + " " + gen(depth - 1, names)

def chain(n, names):
    """imax x1 (imax x2 (... xn)), which Lean's own canonical form takes 2^n steps for"""
    l = gen(1, names)
    for _ in range(n):
        l = "i " + gen(rng.choice([0, 0, 1, 2]), names) + " " + l
        if rng.random() < 0.15:
            l = rng.choice(["s " + l, "m " + gen(1, names) + " " + l])
    return l

def mutate(l):
    toks = l.split(" ")
    k = rng.randrange(len(toks))
    t = toks[k]
    if t == "m": toks[k] = "i"
    elif t == "i": toks[k] = "m"
    elif t == "z": toks[k] = "s z"
    elif t.startswith("p"): toks[k] = rng.choice(["z", "pu", "pv", "s " + t])
    elif t == "s": toks[k] = "s s"
    return " ".join(toks)

for n in range(N):
    names = rng.sample(NAMES, rng.randint(1, 4))
    a = chain(rng.randint(2, DEEP), names) if rng.random() < 0.3 else gen(rng.randint(1, 6), names)
    r = rng.random()
    if r < 0.3: b = gen(rng.randint(1, 6), names)
    elif r < 0.6: b = mutate(a)
    elif r < 0.8: b = "m " + a + " " + gen(2, names)
    elif r < 0.9: b = a
    else: b = "i " + gen(2, names) + " " + a
    if rng.random() < 0.5: a, b = b, a
    print(a + " | " + b)
