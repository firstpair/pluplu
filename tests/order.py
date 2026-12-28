#!/usr/bin/env python3
"""The order of the records in an export must not hide a circle.

There are three types. C and A are one mutual block, B is one of its own. A has
a constructor that takes a B. In half of the cases B has one that takes an A:
then neither block can come first, and the export has to be rejected. The types
are put into records in every way, also two blocks into one record and one block
into two, and the records in every order. Lean replays by names, so that for it
the records make no difference.

Also check an indirect use of a rejected definition, and files without
any declaration.

  tests/order.py BINARY [LEANCHECKER]

Each file is checked with one and eight threads, by both kernels and by the
reference kernel alone, with the search for circles forced, and read as from a
disk. With LEANCHECKER (of Lean 4.38) the expected verdicts are compared with Lean's.
"""
import itertools
import json
import os
import subprocess
import sys
import tempfile
from left_out import Export, c

NAMES = ["A", "B", "C", "mkA", "mkB"]   # 1 to 5
META = {"meta": {"format": {"version": "3.2.0"}}}


def dump(obj):
    return json.dumps(obj, separators=(",", ":"))


def export(records, circle):
    """records: lists of types, 1 to 3."""
    out = [META]
    out += [{"in": i, "str": {"pre": 0, "str": s}} for i, s in enumerate(NAMES, 1)]
    out += [{"il": 1, "succ": 0}, {"ie": 0, "sort": 1}]
    out += [{"ie": i, "const": {"name": i, "us": []}} for i in (1, 2)]
    out += [{"ie": i + 2, "forallE": {"name": 0, "binderInfo": "default", "type": 3 - i, "body": i}} for i in (1, 2)]
    has_ctor = (1, 2) if circle else (1,)
    for rec in records:
        types = [{"name": i, "type": 0, "levelParams": [], "numParams": 0, "numIndices": 0, "numNested": 0,
                  "isRec": False, "isUnsafe": False, "isImpredicative": False, "isK": False,
                  "hasProjections": False, "hasEta": False, "hasLargeElim": True,
                  "all": [2] if i == 2 else [3, 1], "ctors": [i + 3] if i in has_ctor else []} for i in rec]
        ctors = [{"name": i + 3, "type": i + 2, "levelParams": [], "numParams": 0, "numFields": 1, "cidx": 0,
                  "induct": i, "isUnsafe": False} for i in rec if i in has_ctor]
        out.append({"inductive": {"types": types, "ctors": ctors, "recs": []}})
    return "".join(dump(x) + "\n" for x in out)


def partitions(xs):
    if not xs:
        yield []
        return
    for rest in partitions(xs[1:]):
        yield [[xs[0]]] + rest
        for i in range(len(rest)):
            yield rest[:i] + [[xs[0]] + rest[i]] + rest[i + 1:]


def cases():
    for circle in (True, False):
        for p in partitions([1, 2, 3]):
            for order in itertools.permutations(p):
                for inner in itertools.product(*[itertools.permutations(r) for r in order]):
                    name = " | ".join(" ".join("ABC"[i - 1] for i in r) for r in inner)
                    yield ("circle " if circle else "no circle ") + name, export(inner, circle), 1 if circle else 0
    header = dump(META) + "\n"
    yield "header only", header, 0
    yield "header without a newline", header[:-1], 0
    name = [dump({"in": i, "str": {"pre": 0, "str": s}}) + "\n" for i, s in enumerate("AB", 1)]
    yield "header and a name", header + name[0], 0
    # An empty file has nothing wrong in it, but an empty line is no record.
    yield "empty file", "", 0
    yield "one empty line", "\n", 1
    yield "empty lines", "\n\n\n", 1
    yield "a line with a blank", " \n", 1
    yield "empty line before the header", "\n" + header, 1
    yield "empty line after the header", header + "\n", 1
    yield "empty line between names", header + name[0] + "\n" + name[1], 1
    yield "two headers", header * 2, 1
    # The alias checks against the declared type before its definition
    # turns out to be wrong. Unfolding it later need not terminate.
    f = Export()
    f.axiom("A", ("sort", 1))
    f.axiom("B", ("sort", 1))
    f.axiom("b", c("B"))
    f.define("alias", c("A"), c("broken"))
    f.define("broken", c("A"), c("b"))
    f.define("later", c("A"), c("alias"))
    yield "indirect rejection", f.text(), 1


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    binary, oracle = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None
    settings = [("", {}), ("reference kernel", {"PLU_FAST": "0"}), ("search", {"PLU_SEARCH": "1"}),
                ("from a disk", {"PLU_COLD": "1", "PLU_CHUNK": "300"})]
    wrong = n = 0
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "case.ndjson")
        for name, text, want in cases():
            n += 1
            with open(path, "w") as f:
                f.write(text)
            got = {}
            if oracle:
                p = subprocess.run([oracle, "--silent", "--from-export", path], capture_output=True)
                got["Lean"] = 0 if p.returncode == 0 else 1
            for what, more in settings:
                for jobs in ("1", "8"):
                    p = subprocess.run([binary, "-j", jobs, path], capture_output=True, env={**os.environ, **more})
                    got[("-j %s %s" % (jobs, what)).strip()] = p.returncode
            if name == "indirect rejection":
                env = dict(os.environ, PLU_BOTH="1", PLU_FAST="1", PLU_LARGE="16384")
                p = subprocess.run([binary, "-j", "1", path], capture_output=True, env=env)
                got["both"] = p.returncode
                if b"1 rejected, 1 skipped, 0 undecided, 0 disagreements," not in p.stderr:
                    raise SystemExit(p.stderr.decode())
            bad = {k: v for k, v in got.items() if v != want}
            if bad:
                wrong += 1
                print("WRONG %s: expected %d, got %s" % (name, want, bad))
    print("%d cases, %d wrong" % (n, wrong))
    return 1 if wrong or not n else 0


if __name__ == "__main__":
    sys.exit(main())
