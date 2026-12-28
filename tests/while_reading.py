#!/usr/bin/env python3
"""Records that are checked while the rest of the file is still being read.

An export that has to come from a disk is checked in part before anybody knows
all of it. What is accepted then must not depend on anything that only shows
later: that the records are in no order, that they refer to each other in a
circle, that a name is there twice, that the file ends in rubbish.

  tests/while_reading.py BINARY [--oracle LEANCHECKER] [FILE...]

Every case is checked as usual and as if it came from a very slow disk, cut into
small pieces, so that every record is checked before the next piece is looked
at. FILE: exports that have to be accepted either way, and those of less than
10 MB also with their records in another order. With LEANCHECKER (of Lean 4.38)
the expected verdicts are compared with Lean's.

Run it with the checking build (-DPLU_DEBUG) as well: that one can hold threads
up where it matters, and notices when a row is used that is not complete, or
written twice.
"""
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from left_out import Export, app, c, lam, pi, v

A, a = c("A"), c("a")
LINKS = 40


def row(x):
    return json.dumps(x, separators=(",", ":")) + "\n"


def base():
    """A chain of definitions, each made of the one before. The records come last."""
    e = Export()
    e.axiom("A", ("sort", 1))
    e.axiom("B", ("sort", 1))
    e.axiom("a", A)
    e.axiom("b", c("B"))
    e.axiom("f", pi("x", A, A))
    for i in range(LINKS):
        e.define(f"d{i}", A, app(c("f"), c(f"d{i - 1}")) if i else a)
    return e


def is_record(r):
    return "def" in r or "axiom" in r


def records_last(e):
    """All names and rows, and then the records: these may now be put in any order."""
    return [r for r in e.rows if not is_record(r)], [r for r in e.rows if is_record(r)]


def text(rows):
    return "".join(row(r) for r in rows)


def cases():
    """(name, text, exit code, records accepted while reading: at least, to be checked again: yes or no)"""
    good = base()
    n = len([r for r in good.rows if is_record(r)])
    # The last piece of a file is there only when all is: its records do not count.
    yield "in order", text(good.rows), 0, n - 8, False
    # What is named before a record counts as what it is made of. So here every
    # record seems to stand on all the others.
    rest, recs = records_last(good)
    yield "records last", text(rest + recs), 0, n - 8, True

    # In the middle a definition comes before the one that it is made of.
    k = n // 2
    yield "two records the wrong way round", text(rest + recs[:k] + [recs[k + 1], recs[k]] + recs[k + 2:]), 0, 1, True
    yield "the first of the chain last", text(rest + recs[:5] + recs[6:] + [recs[5]]), 0, 1, True

    # d20 is made of d30, which stands on it.
    e = base()
    late = e.term(c("d30"))
    for r in e.rows:
        if "def" in r and r["def"]["name"] == e.names["d20"]:
            r["def"]["value"] = late
    rest, recs = records_last(e)
    yield "a circle", text(rest + recs), 1, 0, None

    for at in (0, 1, LINKS // 2, LINKS - 1):
        e = base()
        wrong = e.term(c("b"))
        for r in e.rows:
            if "def" in r and r["def"]["name"] == e.names[f"d{at}"]:
                r["def"]["value"] = wrong
        rest, recs = records_last(e)
        yield f"a wrong value at {at}", text(rest + recs), 1, 0, None

    # Two ids for one name. d39 is known by its second one only.
    e = base()
    rest, recs = records_last(e)
    twin = len(e.names) + 1
    rows = len(e.terms)
    more = [{"in": twin, "str": {"pre": 0, "str": "d5"}}, {"ie": rows, "const": {"name": twin, "us": []}},
            {"in": twin + 1, "str": {"pre": 0, "str": "last"}}]
    last = {"def": {**recs[-1]["def"], "name": twin + 1, "all": [twin + 1], "value": rows}}
    yield "a name there twice", text(rest + recs + more + [last]), 0, 1, True
    yield "a name declared twice", text(rest + recs + [recs[7]]), 1, 0, None
    again = {"def": {**recs[-1]["def"], "name": twin, "all": [twin]}}
    yield "a name declared twice by two ids", text(rest + recs + more[:1] + [again]), 1, 0, None

    # What shows how many names there are shows too few of them.
    e = base()
    lines, turned = [], 0
    for r in e.rows:
        if "in" in r and r["in"] > 20:
            r = {"str": r["str"], "in": r["in"]}
            turned += 1
        lines.append(r)
    assert turned > 10
    yield "names written the other way round", text(lines), 0, 1, False

    whole = text(base().rows)
    yield "the last line cut off", whole[:-20], 1, 0, None
    yield "rubbish at the end", whole + "{\"ie\":}\n", 1, 0, None
    yield "a row that is there already", whole + row({"ie": 3, "sort": 0}), 1, 0, None
    yield "a row made of a later one", whole + row({"ie": len(good.terms), "app": {"fn": 0, "arg": len(good.terms) + 1}}), 1, 0, None
    # Many numbers that are there already: what is being checked must not be
    # written over in the meantime.
    end = len(good.terms)
    more = "".join(row({"app": {"arg": 0, "fn": 0}, "ie": i}) for i in range(3, end))
    yield "rows that are there already", whole + more, 1, 0, None
    yield "the first rows again and again", whole + more[:1500] * 4, 1, 0, None
    more = "".join(row({"in": i, "str": {"pre": 0, "str": f"new{i}"}}) for i in range(1, len(good.names) + 1))
    yield "names that are there already", whole + more, 1, 0, None
    yield "a level that is there already", whole + row({"il": 1, "succ": 0}) * 30, 1, 0, None
    yield "the whole file twice", whole + whole, 1, 0, None
    yield "one very long line", whole + row({"in": len(good.names) + 1, "str": {"pre": 0, "str": "x" * 30000}}), 0, n - 8, False

    # A definition of many rows is not checked early, one that stands on it is.
    e = base()
    t = a
    for _ in range(20000):
        t = ("app", c("f"), t)
    at = e.term(a)
    fn = e.term(c("f"))
    for _ in range(20000):
        at = e.row("app", {"fn": fn, "arg": at})
    ty, name = e.term(A), e.name("big")
    e.rows.append({"def": dict(name=name, type=ty, value=at, all=[name], hints="abbrev", levelParams=[], safety="safe")})
    e.define("small", A, app(lam("x", A, v("x")), c("big")))
    e.axiom("end", A)
    yield "a large record", text(e.rows), 0, n, False


PAIRS = 150


def twins():
    """Pairs of definitions, one after the other, made of the same new terms.

    They stand at different depths there, so they have different rows, and the
    row that is finished first is what a kernel looks at for both. With small
    pieces two threads read a pair at the same time. If the one with the second
    definition is held up after others can find its row and before the row is
    complete, the first definition must not be checked with it."""
    e = Export()
    e.axiom("A", ("sort", 1))
    e.axiom("g", pi("x", A, pi("y", A, A)))
    for k in range(PAIRS):
        for i in range(4):
            e.axiom(f"c{k}_{i}", A)
            e.term(c(f"c{k}_{i}"))
    g = lambda x, y: app(app(c("g"), x), y)
    for k in range(PAIRS):
        t = None
        for i in range(4):
            new = g(g(v("x"), v("y")), c(f"c{k}_{i}"))
            t = g(t, new) if t else new
        f = lam("y", A, t)
        e.define(f"first{k}", pi("x", A, A), lam("x", A, app(f, v("x"))))
        e.define(f"second{k}", pi("x", A, pi("z", A, A)), lam("x", A, lam("z", A, app(f, v("z")))))
    e.axiom("end", A)
    return text(e.rows)


def shuffled(path, seed):
    """The export with its rows first and then its records in another order."""
    rest, recs = [], []
    with open(path) as f:
        for line in f:
            (recs if re.match(r'\{"(axiom|def|thm|opaque|quot|inductive)":', line) else rest).append(line)
    assert len(recs) > 1000
    random.Random(seed).shuffle(recs)
    return "".join(rest + recs)


def run(binary, path, threads, env):
    r = subprocess.run([binary, "-v", "-j", str(threads), "--stack-mb", "60", path], capture_output=True, text=True,
                       env={**os.environ, **env})
    m = re.search(r"while reading: (\d+) records accepted, .*; (\d+) have to be checked again", r.stderr)
    return r.returncode, (int(m[1]), int(m[2])) if m else (0, 0), r.stderr


def main():
    binary, files, oracle = sys.argv[1], sys.argv[2:], None
    if files[:1] == ["--oracle"]:
        oracle, files = files[1], files[2:]
    bad = done = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, content, code, least, again in cases():
            path = os.path.join(tmp, "case.ndjson")
            with open(path, "w") as f:
                f.write(content)
            ways = [(1, {"PLU_COLD": "0"}), (4, {"PLU_COLD": "0"})]
            ways += [(t, {"PLU_COLD": "2", "PLU_CHUNK": str(k)}) for t in (1, 4) for k in (64, 500, 1500, 4096)]
            ways += [(4, {"PLU_COLD": "1", "PLU_CHUNK": "1000"})]
            # Every record is large here, and put off until there is nothing else to do.
            ways += [(t, {"PLU_COLD": "2", "PLU_CHUNK": k, "PLU_LARGE": "1"}) for t in (1, 4) for k in ("100", "500")]
            ways += [(4, {"PLU_COLD": "2", "PLU_CHUNK": k, "PLU_STALL": s}) for k in ("200", "1000")
                     for s in ("3,1000,500", "3,1000,500,1")]
            for threads, env in ways:
                got, (early, dropped), err = run(binary, path, threads, env)
                done += 1
                ok = got == code
                if ok and code == 0 and env["PLU_COLD"] == "2" and env["PLU_CHUNK"] == "500":
                    ok = early >= least and (dropped > 0) == again
                if not ok:
                    bad += 1
                    print(f"WRONG {name}: {threads} threads, {env}: exit {got}, {early} early, {dropped} again; "
                          f"expected {code}, {least}, {again}\n{err[-600:]}")
            if oracle:
                r = subprocess.run([oracle, "--silent", "--from-export", path], capture_output=True, text=True)
                done += 1
                if (r.returncode == 0) != (code == 0):
                    bad += 1
                    print(f"LEAN DIFFERS {name}: exit {r.returncode}, expected {code}\n{(r.stdout + r.stderr)[-300:]}")
        # Only the checking build (-DPLU_DEBUG) can hold a thread up, and only it
        # notices when a row is used that is not complete.
        path = os.path.join(tmp, "twins.ndjson")
        with open(path, "w") as f:
            f.write(twins())
        held = 0
        for threads in (2, 4, 6):
            for piece in ("300", "600", "1200"):
                env = {"PLU_COLD": "2", "PLU_CHUNK": piece, "PLU_STALL": "1,5000,1000"}
                got, (early, dropped), err = run(binary, path, threads, env)
                done += 1
                m = re.search(r"held up (\d+) times", err)
                held += int(m[1]) if m else 0
                if got or dropped or not early:
                    bad += 1
                    print(f"WRONG twins: {threads} threads, {env}: exit {got}, {early} early, {dropped} again\n{err[-600:]}")
        print(f"threads held up {held} times" if held else "no thread was held up: this is not the checking build")
        for path in files:
            for threads, env in ((8, {"PLU_COLD": "0"}), (8, {"PLU_COLD": "1"}), (8, {"PLU_COLD": "2"}),
                                 (3, {"PLU_COLD": "3"}), (8, {"PLU_COLD": "2", "PLU_CHUNK": "30000"})):
                got, (early, dropped), err = run(binary, path, threads, env)
                done += 1
                if got or dropped or (env["PLU_COLD"] == "2" and not early):
                    bad += 1
                    print(f"WRONG {path}: {threads} threads, {env}: exit {got}, {early} early, {dropped} again\n{err[-600:]}")
            if os.path.getsize(path) > 10 << 20:
                continue
            for seed in range(3):
                with open(os.path.join(tmp, "shuffled.ndjson"), "w") as f:
                    f.write(shuffled(path, seed))
                for threads, env in ((8, {"PLU_COLD": "0"}), (8, {"PLU_COLD": "2"}), (1, {"PLU_COLD": "3"}),
                                     (4, {"PLU_COLD": "2", "PLU_CHUNK": "30000"}), (4, {"PLU_COLD": "3", "PLU_CHUNK": "30000"})):
                    got, (early, dropped), err = run(binary, f.name, threads, env)
                    done += 1
                    if got or dropped != early:
                        bad += 1
                        print(f"WRONG {path}, shuffled with {seed}: {threads} threads, {env}: exit {got}, "
                              f"{early} early, {dropped} again\n{err[-600:]}")
    print(f"{done} runs, {bad} wrong")
    sys.exit(bad != 0)


if __name__ == "__main__":
    main()
