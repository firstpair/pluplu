#!/usr/bin/env python3
"""The small tests with stores of values that are dropped again and again, or
that are full after a few values.

A worker keeps the values it has made until a store has reached a limit, and
gives the memory of a very large one back. When a store is full the fast kernel
gives the declaration up. Small files never get that far, so here the limits
are small. The verdicts must be the same.

Run with python3 tests/stores.py ./pluplu, and with the checking build
(-DPLU_DEBUG): only that has a page behind each array that stops who runs over
its end, and looks whether what was dropped is really gone.
"""
import os
import subprocess
import sys

# PLU_VALUES: closed values, open values, and what counts as very large, all in
# units of 8 bytes. A page of the lines through which values are found stands
# for 2,048 units, or for 8,192 where a page has 16 KB. PLU_VALUE_CAP: how many
# units each store has, the last ones of those that it can have.
SETTINGS = [dict(PLU_VALUES=v) for v in ("1", "1,1,1", "2048,2048,2048", "8192,8192,8192", "20000,20000,8192",
                                         "300000,60000,16384", "4000000,20000,8192")]
SETTINGS += [dict(PLU_VALUE_CAP="20000"), dict(PLU_VALUE_CAP="250000"),
             dict(PLU_VALUE_CAP="20000", PLU_VALUES="8192,8192,8192"),
             dict(PLU_VALUE_CAP="100000", PLU_VALUES="2048,2048,2048")]
# Keep even the larger examples at the smallest initial cache size.
SETTINGS.append(dict(PLU_EVC="6"))


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    failed = 0
    for setting in SETTINGS:
        p = subprocess.run([sys.executable, "tools/test.py", "--bin", sys.argv[1], "--quiet"],
                           env={**os.environ, **setting}, capture_output=True, text=True)
        lines = p.stdout.strip().splitlines() or [p.stderr.strip()]
        ok = f"{lines[-1].split()[0]} right, 0 wrong, 0 declined, 0 errors of {lines[-1].split()[0]} " in lines[-1]
        ok = ok and not lines[-1].startswith("0 ")
        failed += not ok
        name = " ".join(f"{k}={v}" for k, v in setting.items())
        print("ok " if ok else "BAD", f"{name}:", *(lines[-1:] if ok else lines), sep=" ")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
