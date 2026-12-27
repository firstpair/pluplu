#!/usr/bin/env python3
"""The small tests with stores of values that are dropped again and again.

A worker keeps the values it has made until a store is full, and gives the
memory of a very large one back. Small files never get that far, so here the
limits are small. The verdicts must be the same.

Run with python3 tests/stores.py ./pluplu.
"""
import os
import subprocess
import sys

# PLU_VALUES: closed values, open values, and what counts as very large, all in
# units of 8 bytes. A page of the lines through which values are found stands
# for 2,048 units, or for 8,192 where a page has 16 KB.
SETTINGS = ["1", "1,1,1", "2048,2048,2048", "8192,8192,8192", "20000,20000,8192", "300000,60000,16384", "4000000,20000,8192"]


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    failed = 0
    for values in SETTINGS:
        env = {**os.environ, "PLU_VALUES": values}
        p = subprocess.run([sys.executable, "tools/test.py", "--bin", sys.argv[1], "--quiet"],
                           env=env, capture_output=True, text=True)
        lines = p.stdout.strip().splitlines() or [p.stderr.strip()]
        ok = f"{lines[-1].split()[0]} right, 0 wrong, 0 declined, 0 errors of {lines[-1].split()[0]} " in lines[-1]
        ok = ok and not lines[-1].startswith("0 ")
        failed += not ok
        print("ok " if ok else "BAD", f"PLU_VALUES={values}:", *(lines[-1:] if ok else lines), sep=" ")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
