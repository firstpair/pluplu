#!/usr/bin/env python3
"""What the reader finds out about each expression, worked out once more in the plainest way.

usage: rows.py BINARY FILE..

BINARY has to be the checking build (-DPLU_DEBUG). It reads each file in several
ways and compares every row: which variables it reads, whether it names a
universe parameter, and whether what counts as its first copy is one. With
PLU_HASH=0 all hashes in the table of copies look the same, so that nothing but
the exact comparison tells rows from each other.
"""
import os
import re
import subprocess
import sys

WAYS = [{}, {"PLU_HASH": "0"}, {"PLU_HASH": "1", "PLU_COLD": "1"},
        {"PLU_COLD": "3", "PLU_CHUNK": "300000", "PLU_STALL": "2000,1000,2000"},
        {"PLU_COLD": "2", "PLU_CHUNK": "100000", "PLU_HASH": "0", "PLU_STALL": "500,500,300"}]


def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    binary, files = os.path.abspath(sys.argv[1]), sys.argv[2:]
    plain = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    wrong = runs = 0
    for path in files:
        for way in WAYS:
            for jobs in ("1", "4"):
                p = subprocess.run([binary, "--read-only", "-j", jobs, path], env={**plain, "PLU_ROWS": "1", **way}, capture_output=True, text=True, errors="replace")
                said = re.search(r"(\d+) rows are right, (\d+) of them are copies", p.stderr)
                good = p.returncode == 0 and said is not None
                runs += 1
                wrong += not good
                print("%s %s, %s threads, %s: %s" % ("ok" if good else "WRONG", os.path.basename(path), jobs, way,
                                                     said[0] if said else (p.stderr.strip().split("\n") or [""])[-1][:200]), flush=True)
    print("%d runs, %d wrong" % (runs, wrong))
    sys.exit(wrong != 0)


main()
