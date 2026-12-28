#!/usr/bin/env python3
"""Shortcuts for functions on numbers, with the numbers written in every way.

Run with python3 tests/numerals.py ./pluplu [path/to/leanchecker].

Both kernels compute Nat.add, List.set, ByteArray.getAsNat! and others at once
when their arguments are known. An argument is known when it comes out as a
numeral, but also when it comes out as the constant Nat.zero. The second case
was once forgotten in both kernels where a byte is looked up. Then

    getAsNat! b Nat.zero = 0     and     getAsNat! b 0 = 65

both held by rfl, and with them False.

So here each of these functions gets small and large numbers as numerals, as
Nat.zero, as Nat.succ of something, by a definition, a function and a recursion.
The right statements stand in one file. Every wrong one is checked by itself.
"""
import itertools
import json
import math
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import app, c, lam, pi, v

# Two small exports, and what is computed at once with the definitions in them.
BASES = {
    ".data/arena/good/init-prelude.ndjson":
        "add sub mul pow mod div beq ble listLength listConcat listSet listGetFin +size +get",
    ".data/arena/good/perf/magma-string-n4.ndjson":
        "add sub mul pow gcd mod div beq ble land lor shiftLeft shiftRight listLength listConcat listGetD listGetFin listGet",
}
NAT = c("Nat")
ON_NUMBERS = {
    "add": lambda a, b: a + b, "sub": lambda a, b: max(a - b, 0), "mul": lambda a, b: a * b, "pow": pow,
    "gcd": math.gcd, "mod": lambda a, b: a % b if b else a, "div": lambda a, b: a // b if b else 0,
    "beq": lambda a, b: a == b, "ble": lambda a, b: a <= b, "land": lambda a, b: a & b, "lor": lambda a, b: a | b,
    "shiftLeft": lambda a, b: a << b, "shiftRight": lambda a, b: a >> b if b < 1000 else 0,
}
NUMBERS = (0, 1, 3, 2**64 - 1, 2**64)


def n(x):
    return ("nat", x)


def at(name, *levels):
    return ("cl", name, levels)


class File:
    """An export with declarations of ours behind its own."""
    def __init__(self, path):
        self.lines, self.names, self.levels, self.terms = open(path).read().splitlines(), {"": 0}, {0: 0}, {}
        paths, self.next = {0: ""}, dict(name=1, level=1, term=0)
        for line in self.lines:
            r = json.loads(line)
            if "in" in r:
                part = r.get("str") or r.get("num")
                paths[r["in"]] = (paths[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip(".")
                self.names[paths[r["in"]]] = r["in"]
                self.next["name"] = r["in"] + 1
            elif "il" in r:
                self.next["level"] = r["il"] + 1
            elif "ie" in r:
                self.next["term"] = r["ie"] + 1
        self.own = len(self.lines)

    def number(self, kind):
        self.next[kind] += 1
        return self.next[kind] - 1

    def add(self, row):
        self.lines.append(json.dumps(row, separators=(",", ":")))

    def name(self, s):
        if s not in self.names:
            self.names[s] = self.number("name")
            self.add({"in": self.names[s], "str": {"pre": 0, "str": s}})
        return self.names[s]

    def level(self, k):
        if k not in self.levels:
            below = self.level(k - 1)
            self.levels[k] = self.number("level")
            self.add({"il": self.levels[k], "succ": below})
        return self.levels[k]

    def term(self, t, scope=()):
        kind, data = t[0], None
        if kind == "v":
            kind, data = "bvar", scope.index(t[1])
        elif kind == "sort":
            data = self.level(t[1])
        elif kind in ("c", "cl"):
            kind, data = "const", dict(name=self.names[t[1]], us=[self.level(k) for k in (t[2] if kind == "cl" else ())])
        elif kind == "nat":
            kind, data = "natVal", str(t[1])
        elif kind == "bytes":
            kind, data = "byteArrayVal", t[1]
        elif kind == "app":
            f = self.term(t[1], scope)
            data = dict(fn=f, arg=self.term(t[2], scope))
        else:
            ty = self.term(t[2], scope)
            data = dict(type=ty, body=self.term(t[3], (t[1],) + scope), name=0, binderInfo="default")
        key = json.dumps([kind, data], sort_keys=True)
        if key not in self.terms:
            self.terms[key] = self.number("term")
            self.add({kind: data, "ie": self.terms[key]})
        return self.terms[key]

    def declare(self, name, ty, value, kind="thm", **more):
        ty, value, key = self.term(ty), self.term(value), self.name(name)
        self.add({kind: dict(name=key, type=ty, value=value, all=[key], levelParams=[], **more)})


def ways(x):
    """The number x, written in different ways."""
    found = [n(x)]
    if x == 0:
        zero = c("Nat.zero")
        again = app(at("Nat.rec", 1), lam("k", NAT, NAT), zero, lam("k", NAT, lam("h", NAT, v("h"))), n(2))
        found += [zero, c("our zero"), app(lam("x", NAT, v("x")), zero), again]
    else:
        found += [app(c("Nat.succ"), n(x - 1)), app(lam("x", NAT, app(c("Nat.succ"), v("x"))), n(x - 1))]
    if x in (1, 3):
        t = c("Nat.zero")
        for _ in range(x):
            t = app(c("Nat.succ"), t)
        found.append(t)
    return found


def the_list(xs):
    t = app(at("List.nil", 0), NAT)
    for x in reversed(xs):
        t = app(at("List.cons", 0), NAT, n(x), t)
    return t


def statements(native):
    """What is computed, its type, its value, others that it is not, and a variable that it is under."""
    truth = lambda b: c("Bool.true" if b else "Bool.false")
    for op in native:
        if op in ON_NUMBERS:
            for a, b in itertools.product(NUMBERS, repeat=2):
                if op in ("pow", "shiftLeft") and b > 3:
                    continue
                r = ON_NUMBERS[op](a, b)
                for x, y in itertools.product(ways(a), ways(b)):
                    t = app(c("Nat." + op), x, y)
                    if op in ("beq", "ble"):
                        yield op, t, c("Bool"), truth(r), [truth(not r)], None
                    else:
                        yield op, t, NAT, n(r), [n(w) for w in {0, r + 1, a, b, a + b} - {r}], None
    for text in ("", "41", "4142ff"):
        data = bytes.fromhex(text)
        if "+size" in native:
            yield "size", app(c("ByteArray.size"), ("bytes", text)), NAT, n(len(data)), [n(len(data) + 1)], None
        if "+get" in native:
            for i in (0, 1, 2, 3, 2**32, 2**32 + 1, 2**64, 2**64 + 1):
                r = data[i] if i < len(data) else 0
                for x in ways(i):
                    yield ("get", app(c("ByteArray.getAsNat!"), ("bytes", text), x), NAT, n(r),
                           [n(w) for w in {0, r + 1, r + 256, len(data) + 7} - {r}], None)
    xs, numbers = [5, 6, 7], app(at("List", 0), NAT)
    f = lambda name, *args: app(at("List." + name, 0), NAT, *args)
    if "listLength" in native:
        yield "listLength", f("length", the_list(xs)), NAT, n(3), [n(2), n(4), n(0)], None
    for i in range(4):
        for x in ways(i):
            if "listConcat" in native:
                yield "listConcat", f("concat", the_list(xs), x), numbers, the_list(xs + [i]), [the_list([i] + xs), the_list(xs)], None
            if "listSet" in native:
                changed = xs[:i] + [9] + xs[i + 1:] if i < 3 else xs
                yield ("listSet", f("set", the_list(xs), x, n(9)), numbers, the_list(changed),
                       [the_list(w) for w in ([9, 6, 7], [5, 9, 7], [5, 6, 9], xs) if w != changed], None)
            wrong = [n(w) for w in (5, 6, 7, 9) if w != (xs + [9])[i]]
            if "listGetD" in native:
                yield "listGetD", f("getD", the_list(xs), x, n(9)), NAT, n((xs + [9])[i]), wrong, None
            if i < 3 and "listGet" in native:
                some = app(at("Inhabited.mk", 1), NAT, n(9))
                yield "listGet", f("get!Internal", some, the_list(xs), x), NAT, n(xs[i]), wrong, None
            if i < 3 and "listGetFin" in native:
                size = f("length", the_list(xs))
                below = app(at("LT.lt", 0), NAT, c("instLTNat"), x, size)
                yield "listGetFin", f("get", the_list(xs), app(c("Fin.mk"), size, x, v("h"))), NAT, n(xs[i]), wrong, below


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    env["ASAN_OPTIONS"] = "detect_leaks=0"
    modes = ({}, {"PLU_BOTH": "1"}, {"PLU_FAST": "0"})
    rnd, failed, rights, wrongs = random.Random(28), 0, 0, 0

    def run(cmd, more, want, label):
        nonlocal failed
        p = subprocess.run([str(x) for x in cmd], capture_output=True, text=True, stdin=subprocess.DEVNULL, env={**env, **more})
        if p.returncode != want:
            failed += 1
            print("WRONG", label, os.path.basename(cmd[0]), more or "", f"exit {p.returncode}, not {want}:",
                  " ".join((p.stderr + p.stdout).split())[:200], flush=True)

    with tempfile.TemporaryDirectory() as tmp:
        good, bad = Path(tmp) / "right.ndjson", Path(tmp) / "wrong.ndjson"
        for base, native in BASES.items():
            native = native.split()
            said = subprocess.run([sys.argv[1], "-v", "-j", "1", base], capture_output=True, text=True, env=env).stderr
            line = next(x for x in said.splitlines() if x.startswith("prelude:")).replace(";", " ").split()
            if set(native) - set(line):
                raise SystemExit(f"{base}: not computed at once: {sorted(set(native) - set(line))}")

            def state(f, name, t, ty, value, under):
                eq, refl = app(at("Eq", 1), ty, t, value), app(at("Eq.refl", 1), ty, value)
                f.declare(name, pi("h", under, eq) if under else eq, lam("h", under, refl) if under else refl)

            def begin():
                f = File(base)
                f.declare("our zero", NAT, c("Nat.zero"), "def", hints="abbrev", safety="safe")
                return f

            f, chosen = begin(), []
            for k, (op, t, ty, value, others, under) in enumerate(statements(native)):
                state(f, f"right {k}", t, ty, value, under)
                rights += 1
                # All wrong ones with Nat.zero in it for bytes and lists, some of the others.
                if op in ON_NUMBERS:
                    if rnd.random() < 0.012:
                        chosen.append((op, t, ty, rnd.choice(others), under))
                else:
                    chosen += [(op, t, ty, w, under) for w in others]
            good.write_text("\n".join(f.lines) + "\n")
            for more in modes:
                run([sys.argv[1], "-j", "2", good], more, 0, f"{base}: the right ones")
            f = begin()
            for k, (op, t, ty, w, under) in enumerate(chosen):
                state(f, f"wrong {k}", t, ty, w, under)
            bad.write_text("\n".join(f.lines) + "\n")
            for k, (op, t, ty, w, under) in enumerate(chosen):
                wrongs += 1
                for more in modes[::2]:   # one kernel by itself, then the other
                    run([sys.argv[1], "-j", "1", "--only", f"wrong {k}", bad], more, 1, f"{op}: {t} = {w}")
            if sys.argv[2:]:
                run([sys.argv[2], "--silent", "--from-export", good], {}, 0, f"{base}: the right ones")
                for op, t, ty, w, under in rnd.sample(chosen, 20):
                    f = begin()
                    state(f, "wrong", t, ty, w, under)
                    good.write_text("\n".join(f.lines) + "\n")
                    run([sys.argv[2], "--silent", "--from-export", good], {}, 1, f"{op}: {t} = {w}")
    print(f"{rights} right statements and {wrongs} wrong ones: {failed} runs wrong")
    return failed != 0


if __name__ == "__main__":
    sys.exit(main())
