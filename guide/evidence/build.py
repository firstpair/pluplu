"""Full builds of the pinned checker, each followed by two verdicts."""
import csv
import platform
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
REV = "79758f94e65c5fb9f34d06fe1a802c07ffd9bb43"
compiler = ROOT / "build" / f"ftlc-{platform.system()}-{platform.machine()}"
if not compiler.is_file():
    sys.exit("Run make in a clean checkout to fetch the pinned compiler first.")
subprocess.run([compiler, "--version"], stdout=sys.stderr, check=True)
measured = []
log = csv.writer(sys.stdout, lineterminator="\n")
log.writerow(["round", "build_s", "through_both_s", "bytes", "valid", "invalid"])
with tempfile.TemporaryDirectory() as tmp:
    archive = subprocess.check_output(["git", "archive", REV], cwd=ROOT)
    subprocess.run(["tar", "-xf", "-"], cwd=tmp, input=archive, check=True)
    output = Path(tmp) / "pluplu"
    for run in range(12):
        output.unlink(missing_ok=True)
        start = perf_counter()
        subprocess.run(["make", "-s", "pluplu", f"FTLC={compiler}"],
                       cwd=tmp, stdout=sys.stderr, check=True)
        build = perf_counter() - start
        verdicts = [subprocess.run([output, "-j", "1", ROOT / "guide" / "lab" / f"{f}.ndjson"],
                                   stderr=subprocess.DEVNULL, timeout=10).returncode
                    for f in ("good", "bad")]
        elapsed = perf_counter() - start
        if verdicts != [0, 1]:
            sys.exit(f"Unexpected verdicts {verdicts}")
        log.writerow([run, f"{build:.6f}", f"{elapsed:.6f}", output.stat().st_size, *verdicts])
        if run:
            measured.append((build, elapsed))
print("Medians after warmup", *map(median, zip(*measured)), file=sys.stderr)
