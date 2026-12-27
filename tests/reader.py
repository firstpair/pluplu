#!/usr/bin/env python3
"""The reader has a fast way for rows as lean4export writes them, a general one
for all other JSON, and reads a file in chunks by many threads and in pieces.
However it goes, the same must be stored.

usage: reader.py BINARY FILE...
"""
import os
import subprocess
import sys

binary, files = sys.argv[1], sys.argv[2:]


def digest(path, threads, **env):
    r = subprocess.run([binary, "--digest", "-j", str(threads), path], env={**os.environ, **env},
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return r.returncode, r.stdout.decode().split()


bad = 0
for path in files:
    small = os.path.getsize(path) < 1 << 20
    code, want = digest(path, 1, PLU_READER="general")
    ways = [(1, {}), (3, {}), (8, {})]
    ways += [(1, {"PLU_PIECE": str(p)}) for p in ((1, 50, 1000, 40000) if small else (10000, 1000000))]
    for threads, env in ways:
        c, got = digest(path, threads, **env)
        # Which rows are found to be copies may depend on what the threads do.
        same = c == code and (got == want if threads == 1 else got[:1] == want[:1])
        if not same:
            bad += 1
            print(f"DIFFERS {path}: {threads} threads, {env}: {c} {got}, expected {code} {want}")
print(f"{len(files)} files, {bad} differences")
sys.exit(bad != 0)
