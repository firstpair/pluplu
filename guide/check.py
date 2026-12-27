"""Run the book's examples, including the one-byte edit, with two checkers."""
import csv
import json
import os
from pathlib import Path
from statistics import median
import subprocess as sp
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
root = here.parent
lab = here / "lab"
tc = "leanprover/lean4:v4.38.0-rc1"
plu = str(root / "pluplu")
env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
leancmd = ["elan", "run", tc]


def run(args, rc=0, cwd=root, **extra):
    p = sp.run(args, cwd=cwd, capture_output=True, env={**env, **extra}, timeout=90)
    if p.returncode != rc:
        raise RuntimeError((args, p.returncode, p.stdout, p.stderr))
    return p.stdout + p.stderr


def data(name):
    with (here / "evidence" / f"{name}.csv").open() as f:
        return list(csv.DictReader(f))


run(["git", "diff", "--exit-code", "79758f94e65c5fb9f34d06fe1a802c07ffd9bb43",
     "--", "src", "tools", "tests", "Makefile"])
run(["make"])
with TemporaryDirectory() as tmp:
    (Path(tmp) / "Pair.lean").write_bytes((lab / "Pair.lean").read_bytes())
    run(leancmd + ["lean", "-o", "Pair.olean", "Pair.lean"], cwd=tmp)
    good = run(leancmd + ["leanexport", "Pair"], cwd=tmp, LEAN_PATH=".")
    assert len(good.splitlines()) == 19 and good == (lab / "good.ndjson").read_bytes()
    assert good.count(b'"bvar":0') == 1
    assert good.replace(b'"bvar":0', b'"bvar":1') == (lab / "bad.ndjson").read_bytes()

cold, warm = [(lab / name).read_bytes().splitlines() for name in ("cold.ndjson", "warm.ndjson")]
added = [row for row in warm if row not in cold]
assert len(added) == 1 and "def" in json.loads(added[0])
assert [row for row in warm if row not in added] == cold
assert sum("ie" in json.loads(row) for row in cold) == 51
for stem in ("good", "bad", "cold", "warm"):
    path = str(lab / (stem + ".ndjson"))
    expected = int(stem != "good")
    run(leancmd + ["leanchecker", "--from-export", path], expected)
    for j in ("1", "8"):
        cmd = [plu, "-j", j, "-v", path]
        run(cmd, expected)
        run(cmd, expected, PLU_FAST="0")
        assert b"0 disagreements" in run(cmd, expected, PLU_BOTH="1")
    print(stem, "accepted" if not expected else "rejected")
run([plu, "--read-only", str(lab / "bad.ndjson")])
run([plu, str(lab / "missing.ndjson")], 2)
prefix = run(leancmd + ["lean", "--print-prefix"]).decode().strip()
report = run(["python3", "tests/left_out.py", plu, prefix + "/bin/leanchecker"])
assert b"92 cases, 0 wrong" in report
print(report.decode().strip())

rows = data("build")
assert len(rows) == 12 and all((r["valid"], r["invalid"]) == ("0", "1") for r in rows)
assert [round(median(float(r[m]) for r in rows[1:]), 3)
        for m in ["build_s", "through_both_s"]] == [0.202, 0.377]
rows = data("bad")
assert len(rows) == 8
assert [round(sum(float(r[k]) for r in rows), 3) for k in
        ("5f089bb_s", "79758f9_s")] == [19.383, 0.459]
assert [sum(int(r[k]) for r in rows) for k in
        ("5f089bb_instr", "79758f9_instr")] == [125775536297, 935264017]
rows = data("rejections")
assert [round(sum(float(r[k]) for r in rows), 2)
        for k in list(rows[0])[1:]] == [99.92, 3.26, 10.8, 43.85, 52.98]
rows = data("arena-mathlib")
accepted = sorted((float(r["wall_time"]), r["checker"]) for r in rows if r["status"] == "accepted")
assert len(rows) == 38 and len(accepted) == 32
assert [r[1] for r in accepted[:3]] == ["pluplu", "orleans", "aitp"]
assert round((accepted[1][0] - accepted[0][0]) * 1000) == 58
assert [round(float(r["seconds"]), 3) for r in data("clocks")
        if r["checker"] == "pluplu" and r["scored_correct"] == "502"] == [7.46, 8.296]
print("Book measurements verified.")
