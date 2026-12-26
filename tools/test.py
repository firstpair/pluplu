#!/usr/bin/env python3
"""Run a checker over the Lean Kernel Arena small tests and compare verdicts.

good/ must exit 0, bad/ must exit 1, either/ may exit 0 or 1.
"""
import argparse, concurrent.futures, os, subprocess, sys, time
from pathlib import Path

def run(cmd, path, timeout):
    t0 = time.time()
    try:
        p = subprocess.run(cmd + [str(path)], capture_output=True, timeout=timeout)
        return p.returncode, time.time() - t0, p.stderr.decode(errors="replace")[-300:]
    except subprocess.TimeoutExpired:
        return "timeout", time.time() - t0, ""

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin", default="./pluplu")
    ap.add_argument("--dir", default=".data/arena")
    ap.add_argument("--jobs", type=int, default=1, help="threads given to the checker")
    ap.add_argument("--parallel", type=int, default=6, help="checker processes at once")
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--only", default="")
    ap.add_argument("--args", default="")
    ap.add_argument("--slow", type=float, default=2.0, help="report cases slower than this")
    ap.add_argument("--quiet", action="store_true")
    a = ap.parse_args()
    root = Path(a.dir)
    cases = []
    for sub, want in (("good", (0,)), ("bad", (1,)), ("either", (0, 1))):
        for f in sorted((root / sub).rglob("*.ndjson")):
            name = str(f.relative_to(root))
            if a.only and a.only not in name:
                continue
            cases.append((name, f, want))
    cmd = [a.bin, "-j", str(a.jobs)] + a.args.split()
    wrong = declined = errors = ok = 0
    slow = []
    t0 = time.time()
    with concurrent.futures.ThreadPoolExecutor(a.parallel) as ex:
        futs = {ex.submit(run, cmd, f, a.timeout): (name, want) for name, f, want in cases}
        for fut in concurrent.futures.as_completed(futs):
            name, want = futs[fut]
            rc, dt, err = fut.result()
            if dt > a.slow:
                slow.append((dt, name))
            if rc in want:
                ok += 1
            elif rc == 2:
                declined += 1
                print(f"DECLINED {name}: {err.strip().splitlines()[-1] if err.strip() else ''}")
            elif rc in (0, 1):
                wrong += 1
                print(f"WRONG    {name}: exit {rc}, want {want}  {err.strip().splitlines()[-1] if err.strip() else ''}")
            else:
                errors += 1
                print(f"ERROR    {name}: {rc}  {err.strip().splitlines()[-1] if err.strip() else ''}")
    for dt, name in sorted(slow, reverse=True)[:25]:
        if not a.quiet:
            print(f"slow {dt:7.2f}s {name}")
    print(f"{ok} right, {wrong} wrong, {declined} declined, {errors} errors of {len(cases)} in {time.time()-t0:.1f}s")
    return 1 if wrong or errors else 0

if __name__ == "__main__":
    sys.exit(main())
