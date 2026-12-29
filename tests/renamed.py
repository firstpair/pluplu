#!/usr/bin/env python3
"""A wrong file stays wrong when its constants get the names of built-in ones.

usage: renamed.py BINARY DIRECTORY [CONSTANTS [JOBS]]

DIRECTORY: files that have to be rejected, such as the Arena's tests/bad.

Both kernels treat some constants specially, and know them by their names:
Nat.add, Bool.true, Quot.lift, outParam, and so on. A file may declare anything
by such a name. Whatever a rule relies on has to be looked up in the file, or
the name alone makes something true: with a type of its own that is called
Bool.true, a file could prove False.

So here every file is written again with other names, one or a few constants at
a time: a constant gets a built-in name, and whatever had that name before gets
the constant's. All else stays as it was, so the file means the same as before.
The names below the constant's (its constructors, its recursor) move with it.

Some files are wrong only because of a name. Those are looked for by giving the
built-in constants of the file neutral names: if it is accepted then, it says
nothing here. One more is known by its own name, below.

Without its Nat.add a file may have to count to a large number, which never
ends. That is no verdict, so not a wrong one.
"""
import json
from multiprocessing import Pool
import os
from pathlib import Path
import random
import signal
import sys
import tempfile

SPECIAL = """Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.mod Nat.div Nat.beq Nat.ble Nat.land Nat.lor
Nat.xor Nat.shiftLeft Nat.shiftRight Bool Bool.true Bool.false String String.mk String.ofList ByteArray ByteArray.size
ByteArray.getAsNat! Array Array.mk List List.nil List.cons UInt8 UInt8.ofNat Char Char.ofNat Decidable.decide eagerReduce
Quot Quot.mk Quot.lift Quot.ind Eq Eq.refl outParam semiOutParam optParam autoParam _nested _nested.a_1 _kernel_fresh.1
List.rec Nat.rec Bool.rec Eq.rec""".split()
# an inductive type and its constructors, by how many there are
FAMILIES = {1: ["String String.mk", "String String.ofList", "Array Array.mk", "Eq Eq.refl", "UInt8 UInt8.ofNat", "Quot Quot.mk"],
            2: ["Bool Bool.true Bool.false", "Bool Bool.false Bool.true", "Nat Nat.zero Nat.succ", "Nat Nat.succ Nat.zero",
                "List List.nil List.cons", "List List.cons List.nil"]}
ONE = ("name", "param", "induct", "ctor", "typeName")
MANY = ("levelParams", "all", "ctors")
# With the fast kernel, with the reference kernel alone, and as from a very slow
# disk, so that a record is checked before anything after it has been read.
RUNS = ({}, {"PLU_FAST": "0"}, {"PLU_COLD": "2", "PLU_CHUNK": "300"})
# Its Nat is Lean's but for the names of the constructors, and it has a numeral.
MENDED = {("nat-wrong-ctor-names-lit", "Nat Nat.zero Nat.succ for Nat")}


class File:
    def __init__(self, path):
        with open(path, "rb") as f:
            self.rows = [json.loads(l) for l in f if l.strip()]
        self.ids = {}                  # id -> (prefix, last part)
        self.text = {0: ()}
        rest = []
        for r in self.rows:
            if "in" in r:
                k = "str" if "str" in r else "num"
                part = (k, r[k]["str" if k == "str" else "i"])
                self.ids[r["in"]] = (r[k]["pre"], part)
                self.text[r["in"]] = self.text[r[k]["pre"]] + (part,)
            else:
                rest.append(r)
        self.rows = rest
        self.declared = []             # [name] or [type, its constructors ..], as ids
        for r in rest:
            for k in ("axiom", "def", "thm", "opaque", "quot"):
                if k in r:
                    self.declared.append([r[k]["name"]])
            if "inductive" in r:
                for t in r["inductive"]["types"]:
                    self.declared.append([t["name"]] + list(t["ctors"]))

    def write(self, change):
        """change: names (as tuples) -> other names, for these and all below."""
        new, rows = {(): 0}, [self.rows[0]]

        def number(name):
            if name not in new:
                pre = number(name[:-1])
                new[name] = len(new)
                k, x = name[-1]
                rows.append({"in": new[name], k: {"pre": pre, "str" if k == "str" else "i": x}})
            return new[name]

        def renamed(name):
            for n in range(len(name), 0, -1):
                if name[:n] in change:
                    return change[name[:n]] + name[n:]
            return name
        ids = {i: number(renamed(t)) for i, t in self.text.items()}

        def walk(x):
            if isinstance(x, list):
                return [walk(y) for y in x]
            if not isinstance(x, dict):
                return x
            return {k: ids[y] if k in ONE and isinstance(y, int) else
                    [ids[z] for z in y] if k in MANY and all(isinstance(z, int) for z in y) else walk(y) for k, y in x.items()}
        rows += [walk(r) for r in self.rows[1:]]
        return "".join(json.dumps(r, separators=(",", ":"), ensure_ascii=False) + "\n" for r in rows)


def name(s):
    return tuple(("num", int(x)) if x.isdigit() else ("str", x) for x in s.split("."))


def swap(pairs):
    """Each first name for the second and the other way round; None if the names are within each other."""
    r = {}
    for a, b in pairs:
        if a != b:
            r[a], r[b] = b, a
    if len(r) != 2 * sum(a != b for a, b in pairs):
        return None
    return r


def variants(f, most, rng):
    """(what was renamed, the change)"""
    special = [name(s) for s in SPECIAL]
    declared = [d for d in f.declared]
    rng.shuffle(declared)
    last = f.declared[-3:]
    chosen = last + [d for d in declared if d not in last]
    for d in chosen[:most]:
        for x in d[:3]:
            t = f.text[x]
            for s in special:
                c = swap([(t, s)])
                if c:
                    yield "%s for %s" % (show(s), show(t)), c
        for family in FAMILIES.get(len(d) - 1, []) if len(d) > 1 else []:
            to = [name(s) for s in family.split()]
            c = swap(list(zip([f.text[x] for x in d], to)))
            if c:
                yield "%s for %s" % (family, show(f.text[d[0]])), c


def show(t):
    return ".".join(str(x) for _, x in t)


def verdicts(binary, text, folder, seconds=5):
    """The answers of all runs; "time" if one takes too long."""
    path = "%s/%d.ndjson" % (folder, os.getpid())
    # half a surrogate pair can only be written as the escape that it was
    with open(path, "w", encoding="utf-8", errors="backslashreplace") as f:
        f.write(text)
    r = []
    for env in RUNS:
        # Many thousand short runs: this is what starts a program at the least cost.
        pid = os.posix_spawn("/bin/sh", ["sh", "-c", 'ulimit -t %d; exec "$0" -j 1 "$1"' % seconds, binary, path], dict(os.environ, **env),
                             file_actions=[(os.POSIX_SPAWN_OPEN, fd, os.devnull, os.O_RDWR, 0) for fd in (0, 1, 2)])
        code = os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])
        r.append("time" if code in (-signal.SIGXCPU, -signal.SIGKILL) else code)
    return r


loaded = [None, None]


def answer(job):
    binary, folder, path, change = job
    if loaded[0] != path:
        loaded[:] = path, File(path)
    return verdicts(binary, loaded[1].write(change), folder)


def main():
    binary, directory = sys.argv[1:3]
    most = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    rng = random.Random(1)
    seen = {}
    wrong = odd = named = files = 0
    with tempfile.TemporaryDirectory() as folder, Pool(jobs) as pool:
        for path in sorted(Path(directory).rglob("*.ndjson")):
            if path.stat().st_size > 200000:
                continue
            try:
                f = File(path)
                same = f.write({})
            except (ValueError, KeyError, TypeError, IndexError, AttributeError):
                odd += 1               # not even well-formed
                continue
            halves = any("\ud800" <= ch <= "\udfff" for t in f.text.values() for _, x in t for ch in str(x))
            if halves or any(v != 1 for v in verdicts(binary, same, folder)):
                odd += 1
                continue
            # neutral names for all that it declares by a built-in one
            there = {t for t in f.text.values()}
            neutral = {name(s): (("str", "plain%d" % i),) for i, s in enumerate(SPECIAL) if name(s) in there and "." not in s}
            neutral.update({name(s): (("str", "plain%d" % i),) for i, s in enumerate(SPECIAL) if name(s) in there and "." in s})
            by_name = 0 in verdicts(binary, f.write(neutral), folder)
            files += 1
            work = list(variants(f, most, rng))
            for (what, _), r in zip(work, pool.imap(answer, [(binary, folder, path, c) for _, c in work], 16)):
                for v in r:
                    seen[v] = seen.get(v, 0) + 1
                bad = 0 in r or any(v not in (0, 1, 2, "time") for v in r)
                if bad and (by_name or (path.stem, what) in MENDED) and all(v in (0, 1, 2) for v in r):
                    named += 1
                elif bad:
                    wrong += 1
                    print("WRONG %s, %s: %s" % (path, what, r), flush=True)
    print("%d files, %s: %d wrong; %d accepted of files that are wrong only by a name; %d files left out"
          % (files, ", ".join("%d times %s" % (n, v) for v, n in sorted(seen.items(), key=str)), wrong, named, odd))
    sys.exit(wrong != 0 or files == 0)


if __name__ == "__main__":
    main()
