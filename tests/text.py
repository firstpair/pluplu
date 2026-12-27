#!/usr/bin/env python3
"""The reader's fast ways know the lines of lean4export by heart. What is not
exactly such a line they must leave to the general reader. Here one byte of a
line is replaced, left out or added, at every place of a line of every kind and
with numbers of every length that the files have, and either reader must come to
the same.

usage: text.py BINARY [--lines N] [--parallel N] FILE...

--lines: take lines from the first N of a file (3000 unless told otherwise).
"""
import argparse
import multiprocessing
import os
import re
import subprocess
import sys
import tempfile

NUMBER = re.compile(rb"\d+")
STRING = re.compile(rb'"(str|strVal|natVal|githash|version)":"(?:[^"\\]|\\.)*"')
OTHERS = set(b'019/:; "\',.-+{}[]\\\n\t\0\x01a\x7f\x80\xb0\xff')


def shape(line):
    line = STRING.sub(rb'"\1":""', line)
    return NUMBER.sub(lambda m: b"%d" % len(m.group()), line)


def digest(binary, path, reader):
    r = subprocess.run([binary, "--digest", "-j", "1", path], env={**os.environ, "PLU_READER": reader},
                       stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    return r.returncode, r.stdout


def changes(line):
    yield "nothing", line
    for i, c in enumerate(line):
        near = {c ^ 1, c ^ 0x20, c ^ 0x80, (c + 1) & 255, (c - 1) & 255}
        for x in sorted((near | OTHERS) - {c}):
            yield f"byte {i} is {x}", line[:i] + bytes([x]) + line[i + 1:]
        yield f"without byte {i}", line[:i] + line[i + 1:]
        for x in sorted({c} | set(b"01 ")):
            yield f"{x} before byte {i}", line[:i] + bytes([x]) + line[i:]
        yield f"ends before byte {i}", line[:i]


def job(j):
    """All changes of one line. The lines before it and a few after it stay."""
    binary, before, line, after = j
    bad, n, good = [], 0, 0
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "t.ndjson")
        for what, text in changes(line):
            with open(path, "wb") as f:
                f.write(before + text + after)
            fast, general = digest(binary, path, "fast"), digest(binary, path, "general")
            n += 1
            good += general[0] == 0
            if fast != general:
                bad.append((what, text, fast, general))
    return n, good, bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("files", nargs="+")
    ap.add_argument("--lines", type=int, default=3000)
    ap.add_argument("--parallel", type=int, default=os.cpu_count())
    args = ap.parse_args()
    jobs, seen = [], set()
    for path in args.files:
        with open(path, "rb") as f:
            lines = [next(f, b"") for _ in range(args.lines + 3)]
        text, at = b"".join(lines), 0
        for i, line in enumerate(lines[:args.lines]):
            if line and len(line) < 400 and shape(line) not in seen:
                seen.add(shape(line))
                jobs.append((args.binary, text[:at], line, b"".join(lines[i + 1:i + 4])))
            at += len(line)
    total = good = wrong = 0
    with multiprocessing.Pool(args.parallel) as pool:
        for n, g, bad in pool.imap_unordered(job, sorted(jobs, key=lambda j: -len(j[1]))):
            total, good, wrong = total + n, good + g, wrong + len(bad)
            for what, text, fast, general in bad[:3]:
                print(f"DIFFERS: {what}: {text!r}: {fast}, expected {general}", flush=True)
    print(f"{len(jobs)} kinds of lines, {total} changes, {good} of them can be read, {wrong} differences")
    return wrong != 0


if __name__ == "__main__":
    sys.exit(main())
