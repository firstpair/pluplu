#!/usr/bin/env python3
"""Universe levels and names that are deeper than the stack.

Run with python3 tests/deep.py ./pluplu.

A hundred definitions, each at the level of the one before it with a thousand
things around, make a level a hundred thousand deep in a small file. Whatever
goes down such a level by calling itself has to look at the stack, and may give
up when that is full (exit 2). It must not crash, nor get a verdict wrong.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import Export


class File(Export):
    """Declarations with the universe parameters v and u, or others."""
    def __init__(self, *params):
        super().__init__()
        self.levels = 1
        self.params = [self.name(x) for x in ("v", "u")] if not params else [self.long_name(x, parts) for x, parts in params]
        self.v, self.u = (self.level("param", x) for x in self.params)
        self.prop = self.row("sort", 0)
        self.declare("axiom", "Z", self.prop)
        self.declare("axiom", "z", self.at("Z", self.u))

    def long_name(self, first, parts):
        key = self.name(first)
        for i in range(parts):
            self.names[first, i] = len(self.names) + 1
            self.rows.append({"in": self.names[first, i], "str": {"pre": key, "str": "x"}})
            key = self.names[first, i]
        return key

    def level(self, kind, data):
        self.levels += 1
        self.rows.append({"il": self.levels, kind: data})
        return self.levels

    def at(self, name, level):
        return self.row("const", dict(name=self.name(name), us=[self.v, level]))

    def declare(self, kind, name, ty, value=None):
        n = self.name(name)
        more = dict(isUnsafe=False) if kind == "axiom" else dict(value=value, all=[n])
        if kind == "def":
            more.update(hints="abbrev", safety="safe")
        self.rows.append({kind: dict(name=n, levelParams=self.params, type=ty, **more)})

    def around(self, kind, times, l):
        for _ in range(times):
            l = self.level("succ", l) if kind == "succ" else self.level(kind, [self.v, l])
        return l

    def chain(self, name, kind, steps, times, first):
        """name i.{v, u} is Z at the level first(u) with `steps * i` things around, and p-name i proves it."""
        self.declare("def", f"{name} 0", self.prop, self.at("Z", first))
        self.declare("def", f"p-{name} 0", self.at(f"{name} 0", self.u), self.at("z", first))
        more = self.around(kind, steps, self.u)
        for i in range(times):
            self.declare("def", f"{name} {i + 1}", self.prop, self.at(f"{name} {i}", more))
            self.declare("def", f"p-{name} {i + 1}", self.at(f"{name} {i + 1}", self.u), self.at(f"p-{name} {i}", more))


def files():
    for right in (True, False):
        # u + 100000, made in two ways
        f = File()
        f.chain("a", "succ", 1000, 100, f.u)
        f.chain("b", "succ", 2000, 50, f.u if right else f.level("succ", f.u))
        f.declare("thm", "end", f.at("a 100", f.u), f.at("p-b 50", f.u))
        yield "successors", right, f
        for kind, steps, times in (("max", 200, 100), ("imax", 80, 100)):
            # max v (max v (... u)) is max v u, and the same with imax
            f = File()
            f.chain("a", kind, steps, times, f.u)
            f.declare("thm", "end", f.at(f"a {times}", f.u), f.at("z", f.level(kind, [f.v, f.u]) if right else f.u))
            yield kind, right, f
        # Which comes first shows only at the other end of the two names.
        f = File(("a", 20000), ("b", 20000))
        f.declare("thm", "end", f.at("Z", f.level("max", [f.v, f.u])), f.at("z", f.level("max", [f.u, f.v]) if right else f.u))
        yield "names", right, f


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    env = {k: x for k, x in os.environ.items() if not k.startswith("PLU_")}
    env["ASAN_OPTIONS"] = "detect_leaks=0"
    runs = failed = gave_up = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "deep.ndjson"
        for label, right, f in files():
            path.write_text(f.text())
            for stack in ("1", "1024"):
                for more in ({}, {"PLU_FAST": "0"}):
                    p = subprocess.run([sys.argv[1], "-j", "1", "--stack-mb", stack, str(path)], env={**env, **more},
                                       capture_output=True, text=True, stdin=subprocess.DEVNULL, timeout=300)
                    runs += 1
                    gave_up += p.returncode == 2
                    if p.returncode not in ((0 if right else 1,) + ((2,) if stack == "1" else ())):
                        failed += 1
                        print("WRONG", label, "right" if right else "wrong", f"stack {stack} MB", more or "",
                              f"exit {p.returncode}: {' '.join((p.stderr + p.stdout).split())[:200]}", flush=True)
    print(f"{runs} runs, {gave_up} of them gave up, {failed} wrong")
    return failed != 0


if __name__ == "__main__":
    sys.exit(main())
