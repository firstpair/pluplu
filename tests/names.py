#!/usr/bin/env python3
"""Two ids may spell one name. The names of a large file are indexed while it is
read, by many threads: twins have to be found wherever they are.

usage: names.py BINARY FILE

FILE: an export of some megabytes that has Lean's Bool, such as the Arena's
init-prelude.
"""
import json
import os
import subprocess
import sys
import tempfile

binary, path = sys.argv[1:3]
with open(path, "rb") as f:
    text = f.read()
lines = text.splitlines()
names, rows = {}, 0
for l in lines:
    if l.startswith(b'{"in":'):
        x = json.loads(l)
        names[x["in"]] = (x["str"]["pre"], x["str"]["str"]) if "str" in x else (x["num"]["pre"], x["num"]["i"])
    elif b'"ie":' in l:
        rows += 1
nnames = max(names) + 1
ids = {v: k for k, v in names.items()}
Bool = ids[0, "Bool"]
true = ids[Bool, "true"]


def name(i, pre, s):
    return {"in": i, "str": {"pre": pre, "str": s}}


def const(i, n):
    return {"const": {"name": n, "us": []}, "ie": i}


def axiom(n, t):
    return {"axiom": {"isUnsafe": False, "levelParams": [], "name": n, "type": t}}


def definition(n, t, v):
    return {"def": {"all": [n], "hints": "abbrev", "levelParams": [], "name": n, "safety": "safe", "type": t, "value": v}}


N, E = nnames, rows
new = name(N, 0, "a new name")
cases = {
    "a type by its twin": ([new, name(N + 1, 0, "Bool"), const(E, N + 1), axiom(N, E)], 0),
    "a constructor by the twin of its prefix": (
        [new, name(N + 1, 0, "Bool"), name(N + 2, N + 1, "true"), const(E, Bool), const(E + 1, N + 2),
         definition(N, E, E + 1)], 0),
    "an unknown name": ([new, name(N + 1, 0, "Boo1"), const(E, N + 1), axiom(N, E)], 1),
    "a twin declared again": ([name(N, 0, "Bool"), const(E, Bool), axiom(N, E)], 1),
    "the twin of a twin": (
        [new] + [name(N + 1 + i, 0, "Bool") for i in range(50)] + [const(E, N + 50), axiom(N, E)], 0),
    "many twins": (
        [name(N + i, *names[i + 1]) for i in range(nnames - 1) if isinstance(names[i + 1][1], str)][:1]
        + [const(E, Bool), axiom(N, E)], 1),
    # What follows is out of order: the ids have been given before.
    "names once more": ([name(i, 0, "x" * (i % 300)) for i in range(1, nnames)], 1),
    "numbers for names": ([{"in": i, "num": {"i": i, "pre": 0}} for i in range(1, nnames)], 1),
}
bad = 0
with tempfile.TemporaryDirectory() as d:
    p = os.path.join(d, "t.ndjson")
    for what, (more, want) in cases.items():
        tail = b"".join(json.dumps(x, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode() + b"\n" for x in more)
        with open(p, "wb") as f:
            f.write(text + tail)
        got = {}
        for threads in (1, 2, 8):
            for _ in range(1 if threads == 1 else 5 if want == 0 else 25):
                c = subprocess.run([binary, "-j", str(threads), p], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
                got[c] = got.get(c, 0) + 1
        ok = set(got) == {want}
        bad += not ok
        print(f"{'ok ' if ok else 'BAD'} {what}: {got}, expected {want}", flush=True)
sys.exit(bad != 0)
