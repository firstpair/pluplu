"""Recreate the 190 historical inputs and compare verdicts with the saved run.

Run in the complete guide clone. Uses only the original PluPlu repository's
pinned test generator and builds from the three historical source trees.
"""
from pathlib import Path
import csv
import hashlib
import json
import os
import platform
import runpy
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SHAS = [
    "300d6f8bc780588f2ad6b61fcca60a4d7057fcc3",
    "fd9ab824c56edc3653cc83d14065b7948fafc4b4",
    "79758f94e65c5fb9f34d06fe1a802c07ffd9bb43",
]
compiler = ROOT / "build" / f"ftlc-{platform.system()}-{platform.machine()}"
env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
with tempfile.TemporaryDirectory() as td:
    tmp = Path(td)
    for rev in SHAS:
        tree = tmp / rev
        tree.mkdir()
        archive = sp.check_output(["git", "archive", rev], cwd=ROOT)
        sp.run(["tar", "-xf", "-"], cwd=tree, input=archive, check=True)
        sp.run(["make", "-s", "pluplu", f"FTLC={compiler}"], cwd=tree, check=True)
    gen_path = tmp / SHAS[1] / "tests/left_out.py"
    assert hashlib.sha256(gen_path.read_bytes()).hexdigest() == (
        "3b72a84509ab578221e68c085b075710fb61b1fb224aa3cb355e425725661a37")
    gen = runpy.run_path(str(gen_path))
    with Path(__file__).with_name("history.csv").open() as f:
        saved = {r["file"]: r for r in csv.DictReader(f)}
    for valid in (True, False):
        for n, case in enumerate(gen["cases"](valid), 1):
            lines = gen["export"](*case).encode().splitlines(keepends=True)
            defs = [i for i, line in enumerate(lines) if "def" in json.loads(line)]
            assert len(defs) == 6
            before = set(defs[:-1])
            omit = {"all": set(), "none": before}
            if n == 1:
                for i, d in enumerate(sorted(before), 1):
                    omit[f"only{i}"] = before - {d}
            for label, dropped in omit.items():
                name = f"{n:02d}-{'good' if valid else 'bad'}-{label}.ndjson"
                r = saved.pop(name)
                data = b"".join(line for i, line in enumerate(lines) if i not in dropped)
                path = tmp / name
                path.write_bytes(data)
                if n == 1 and not valid and label in ("only1", "none"):
                    state = "warm" if label == "only1" else "cold"
                    assert data == (ROOT / "guide/lab" / f"{state}.ndjson").read_bytes()
                assert int(r["expected"]) == int(not valid)
                for rev in SHAS:
                    got = sp.run([tmp / rev / "pluplu", "-j", "1", path], env=env,
                                 capture_output=True, timeout=10).returncode
                    assert int(r[rev[:7]]) == got, (rev, name, got)
    assert not saved
print("Reproduced 190 verdicts for each of three builds.")
