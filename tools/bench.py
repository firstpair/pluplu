#!/usr/bin/env python3
"""Time checkers on the same files, taking turns, so that a machine that gets
slower or faster meanwhile does the same to all of them.

  tools/bench.py --rounds 5 --threads 8 --files init.ndjson mathlib.ndjson -- ./pluplu ./pluplu-old

A checker is a path, or NAME=COMMAND with options of its own; {file} and
{threads} are filled in, and without {file} it gets `-j THREADS FILE`:

  tools/bench.py --files init.ndjson -- new=./pluplu 'other=./other check -t {threads} {file}'

--cold drops the file from memory before each run (Linux only). Wall time is
from the start of the process until it is gone, so reading, admission and the
release of memory all count. All that is needed to repeat the figures goes to
the top: machine, contents of the programs and, with --hash, of the files.
"""
import argparse, hashlib, json, os, platform, shlex, shutil, statistics, subprocess, sys, time

def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()

def machine():
    cpu = platform.processor() or platform.machine()
    try:
        if sys.platform == "darwin":
            cpu = subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], capture_output=True, text=True).stdout.strip()
        else:
            cpu = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
    except (OSError, StopIteration):
        pass
    memory = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30
    may = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count()
    return f"{cpu}, {may} of {os.cpu_count()} processors, {memory:.0f} GiB, {platform.system()} {platform.release()}"

def forget(path):
    fd = os.open(path, os.O_RDONLY)
    os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_DONTNEED)
    os.close(fd)

def once(cmd):
    begun = time.monotonic()
    pid = os.fork()
    if pid == 0:
        try:
            null = os.open(os.devnull, os.O_RDWR)
            for fd in (0, 1, 2):
                os.dup2(null, fd)
            os.execvp(cmd[0], cmd)
        finally:
            os._exit(127)
    _, status, used = os.wait4(pid, 0)
    wall = time.monotonic() - begun
    peak = used.ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
    return dict(wall=wall, user=used.ru_utime, system=used.ru_stime, peak_mib=peak, exit=os.waitstatus_to_exitcode(status))

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--files", nargs="+", required=True)
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--threads", type=int, default=os.cpu_count())
    ap.add_argument("--cold", action="store_true", help="drop the file from memory before each run")
    ap.add_argument("--expect", type=int, default=0, help="the exit code of a right answer")
    ap.add_argument("--hash", action="store_true", help="tell the SHA-256 of each file")
    ap.add_argument("--json", help="write every single run to this file")
    ap.add_argument("checkers", nargs="+")
    a = ap.parse_args()
    if a.cold and not hasattr(os, "posix_fadvise"):
        ap.error("--cold needs Linux")
    checkers = {}
    for c in a.checkers:
        name, eq, cmd = c.partition("=")
        if not eq or "/" in name:
            name, cmd = os.path.basename(c.split()[0]), c
        if name in checkers:
            ap.error(f"two checkers are called {name}: use NAME=COMMAND")
        words = shlex.split(cmd)
        program = shutil.which(words[0])
        if not program:
            ap.error(f"no program {words[0]}")
        checkers[name] = words if any("{file}" in w for w in words) else words + ["-j", "{threads}", "{file}"]
        print(f"{name}: {cmd}, SHA-256 {sha(program)}")
    print(f"{time.strftime('%Y-%m-%d %H:%M %Z')}, {machine()}, load {os.getloadavg()[0]:.1f}; "
          f"{a.threads} threads, {a.rounds} rounds, files {'dropped from memory before each run' if a.cold else 'in memory'}")
    width = max(map(len, checkers))
    runs, bad = [], 0
    for path in a.files:
        print(f"\n{os.path.basename(path)}, {os.path.getsize(path)} bytes" + (f", SHA-256 {sha(path)}" if a.hash else ""), flush=True)
        if not a.cold:
            with open(path, "rb", buffering=0) as f:   # into memory, for all alike
                buf = bytearray(1 << 22)
                while f.readinto(buf):
                    pass
        here = {name: [] for name in checkers}
        for r in range(a.rounds):
            for name in list(checkers)[:: 1 if r % 2 == 0 else -1]:
                if a.cold:
                    forget(path)
                one = once([w.replace("{file}", path).replace("{threads}", str(a.threads)) for w in checkers[name]])
                here[name].append(one)
                runs.append(dict(one, checker=name, file=os.path.basename(path), round=r, cold=a.cold, threads=a.threads))
        for name, xs in here.items():
            mid = lambda k: statistics.median(x[k] for x in xs)
            walls, codes = [x["wall"] for x in xs], sorted({x["exit"] for x in xs})
            wrong = codes != [a.expect]
            bad += wrong
            print(f"  {name:{width}}  wall {mid('wall'):7.3f} s ({min(walls):.3f} to {max(walls):.3f})  CPU {mid('user') + mid('system'):7.2f} s "
                  f"({mid('system'):.2f} in the system)  peak {max(x['peak_mib'] for x in xs):5.0f} MiB" + (f"  EXIT {codes}" if wrong else ""), flush=True)
    print(f"\nload at the end {os.getloadavg()[0]:.1f}")
    if a.json:
        with open(a.json, "w") as f:
            json.dump(runs, f, indent=1)
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
