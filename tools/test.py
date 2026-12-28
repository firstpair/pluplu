#!/usr/bin/env python3
"""Run a checker over the Lean Kernel Arena's small tests and compare verdicts.

good/ must exit 0, bad/ must exit 1, either/ may exit 0 or 1. A run without any
test fails. So does a test with a sanitizer's report, whatever its exit code: a
report may end with 1, like a rejection.

--strict is for releases. It wants every file that tests/arena.txt lists, with
the contents noted there, and takes a decline for a failure.
"""
import argparse, concurrent.futures, hashlib, os, re, subprocess, sys, time
from pathlib import Path

LIST = Path(__file__).resolve().parent.parent / "tests" / "arena.txt"
REPORT = re.compile(rb"^.*(?:(?:ERROR|WARNING): \w+Sanitizer|: runtime error: ).*$", re.M)

def run(cmd, path, timeout):
    t0 = time.time()
    try:
        p = subprocess.run(cmd + [str(path)], capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", time.time() - t0, ""
    report = REPORT.search(p.stderr)
    last = p.stderr.decode(errors="replace").strip().splitlines()[-1:]
    if report:
        return f"exit {p.returncode} with a report", time.time() - t0, report.group().decode(errors="replace")[:300]
    return p.returncode, time.time() - t0, last[0][:300] if last else ""

def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest() if hasattr(hashlib, "file_digest") else hashlib.sha256(f.read()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bin", default="./pluplu")
    ap.add_argument("--dir", default=".data/arena")
    ap.add_argument("--jobs", type=int, default=1, help="threads given to the checker")
    ap.add_argument("--parallel", type=int, default=6, help="checker processes at once")
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--only", default="")
    ap.add_argument("--args", default="")
    ap.add_argument("--slow", type=float, default=2.0, help="report cases slower than this")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--strict", action="store_true", help="fail on declines and on files that are missing or changed")
    ap.add_argument("--write-list", action="store_true", help=f"note the files that are there in {LIST.name}, and run nothing")
    a = ap.parse_args()
    root = Path(a.dir)
    cases = []
    for sub, want in (("good", (0,)), ("bad", (1,)), ("either", (0, 1))):
        for f in sorted((root / sub).rglob("*.ndjson")):
            name = str(f.relative_to(root))
            if a.only and a.only not in name:
                continue
            cases.append((name, f, want))
    if a.write_list:
        LIST.write_text("".join(f"{digest(f)} {name}\n" for name, f, _ in sorted(cases)))
        print(f"{len(cases)} files noted in {LIST}")
        return 0
    missing = changed = 0
    if a.strict:
        there = {name: f for name, f, _ in cases}
        for line in LIST.read_text().splitlines():
            sha, name = line.split(" ", 1)
            if a.only and a.only not in name:
                continue
            if name not in there:
                missing += 1
                print(f"MISSING  {name}")
            elif digest(there[name]) != sha:
                changed += 1
                print(f"CHANGED  {name}")
    if not cases:
        print(f"no tests found in {root}" + (f" with {a.only!r} in their names" if a.only else ""))
        return 2
    cmd = [a.bin, "-j", str(a.jobs)] + a.args.split()
    wrong = declined = errors = ok = 0
    slow = []
    t0 = time.time()
    with concurrent.futures.ThreadPoolExecutor(a.parallel) as ex:
        futs = {ex.submit(run, cmd, f, a.timeout): (name, want) for name, f, want in cases}
        for fut in concurrent.futures.as_completed(futs):
            name, want = futs[fut]
            rc, dt, said = fut.result()
            if dt > a.slow:
                slow.append((dt, name))
            if rc in want:
                ok += 1
            elif rc == 2:
                declined += 1
                print(f"DECLINED {name}: {said}")
            elif rc in (0, 1):
                wrong += 1
                print(f"WRONG    {name}: exit {rc}, want {want}  {said}")
            else:
                errors += 1
                print(f"ERROR    {name}: {rc}  {said}")
    for dt, name in sorted(slow, reverse=True)[:25]:
        if not a.quiet:
            print(f"slow {dt:7.2f}s {name}")
    files = f"; {missing} files missing, {changed} changed" if a.strict else ""
    print(f"{ok} right, {wrong} wrong, {declined} declined, {errors} errors of {len(cases)} in {time.time()-t0:.1f}s{files}")
    return 1 if wrong or errors or missing or changed or (a.strict and declined) else 0

if __name__ == "__main__":
    sys.exit(main())
