#!/usr/bin/env python3
"""What is checked while the file is read gets the verdict that it gets later.

usage: early.py BINARY COUNT [JOBS [SEED]] FILE_OR_DIRECTORY..

From a slow disk, records are checked before the rest of the file is there, with
nothing in scope but what stands before them. What is accepted then is not
looked at again. So nothing that comes later may change it: a constant that has
the name of a recursor or of one of the kernel's own, a second declaration of a
name, a name that means something to the kernel and turns up only now, a record
that stands before the one it needs.

Each file is taken apart and written again with a few such changes made at
random. Every row is written right before the first record that needs it, so
that names, too, turn up as late as they can. Then the file is checked as if it
came from memory, in several ways as if from a very slow disk, and from the last
record to the first, so that each has its turn before those that it stands on.
The exit codes have to be the same. A record that stands on a wrong one may keep
a kernel busy for ever. So one thread always keeps to the order of the file, but
from the last record to the first none does: there it says nothing if the time
runs out, and as little if the first way takes too long.

Prints each file for which this is not so, with the changes, and keeps it. The
files in `found` come first: something is wrong in each, and with some of them
earlier versions crashed or never came to an end.
"""
import json
from multiprocessing import Pool
import os
from pathlib import Path
import random
import signal
import subprocess
import sys
import tempfile

WAYS = ({"PLU_COLD": "2", "PLU_CHUNK": "100"}, {"PLU_COLD": "2", "PLU_CHUNK": "1500"}, {"PLU_COLD": "3", "PLU_CHUNK": "400"},
        {"PLU_COLD": "2", "PLU_CHUNK": "300", "PLU_LARGE": "20"}, {"PLU_COLD": "2", "PLU_CHUNK": "300", "PLU_PARTS": "1"})
BACKWARDS = {"PLU_COLD": "0", "PLU_LARGE": "0"}
FOUND = Path(__file__).resolve().parent / "found"
DECLS = ("def", "thm", "axiom", "opaque", "quot", "inductive")
# where a record or a row refers to names, levels and expressions; "*" for each of a list
NAMES = {"str": ["pre"], "num": ["pre"], "const": ["name"], "lam": ["name"], "forallE": ["name"], "letE": ["name"], "proj": ["typeName"],
         "decl": ["name", "all*", "levelParams*", "ctors*", "induct"], "rule": ["ctor"]}
EXPRS = {"app": ["fn", "arg"], "lam": ["type", "body"], "forallE": ["type", "body"], "letE": ["type", "value", "body"], "proj": ["struct"],
         "mdata": ["expr"], "decl": ["type", "value"], "rule": ["rhs"]}
WORDS = ("rec rec_1 rec_2 rec_01 mk below outParam semiOutParam optParam autoParam _nested Nat Bool true String Quot lift ind Eq refl u u_1 "
         "motive t zero succ add List cons nil _kernel_fresh").split()


class File:
    def __init__(self, path):
        self.names, self.levels, self.exprs, self.decls = {0: None}, {0: "zero"}, {}, []
        with open(path, "rb") as f:
            rows = [json.loads(l) for l in f if l.strip()]
        self.meta = rows[0]
        for r in rows[1:]:
            if "in" in r:
                self.names[r.pop("in")] = r
            elif "il" in r:
                self.levels[r.pop("il")] = r
            elif "ie" in r:
                self.exprs[r.pop("ie")] = r
            else:
                (kind,) = r
                self.decls.append((kind, r[kind]))

    def copy(self):
        f = File.__new__(File)
        f.meta, f.names, f.levels, f.exprs, f.decls = self.meta, dict(self.names), dict(self.levels), dict(self.exprs), list(self.decls)
        return f

    def add(self, table, row):
        i = max(table) + 1
        table[i] = row
        return i

    def text(self):
        out = [json.dumps(self.meta, separators=(",", ":"))]
        new = {"in": {0: 0}, "il": {0: 0}, "ie": {}}

        def put(row, key, old):
            n = new[key][old] = len(new[key])
            # as Lean's exporter has it; by the last line that begins with "in" the reader knows how many names there are
            out.append(json.dumps({**row, key: n} if key == "ie" else {key: n, **row}, separators=(",", ":")))

        def name(i):
            todo = []
            while i not in new["in"]:
                todo.append(i)
                r = self.names[i]
                i = r["str"]["pre"] if "str" in r else r["num"]["pre"]
            for i in reversed(todo):
                r = self.names[i]
                k = "str" if "str" in r else "num"
                put({k: {**r[k], "pre": new["in"][r[k]["pre"]]}}, "in", i)
            return new["in"][i if not todo else todo[0]]

        def level(i):
            if i in new["il"]:
                return new["il"][i]
            r = self.levels[i]
            (k,) = r
            v = r[k]
            row = {k: name(v) if k == "param" else level(v) if k == "succ" else [level(x) for x in v]}
            put(row, "il", i)
            return new["il"][i]

        def expr(top):
            todo = [top]
            while todo:
                i = todo[-1]
                if i in new["ie"]:
                    todo.pop()
                    continue
                r = self.exprs[i]
                (k,) = [x for x in r]
                v = r[k]
                need = [v[x] for x in EXPRS.get(k, ()) if v[x] not in new["ie"]]
                if need:
                    todo += need
                    if len(todo) > 10000000:
                        raise ValueError("terms in a circle")
                    continue
                if k == "sort":
                    v = level(v)
                elif k == "const":
                    v = {"name": name(v["name"]), "us": [level(x) for x in v["us"]]}
                elif isinstance(v, dict):
                    v = dict(v)
                    for x in NAMES.get(k, ()):
                        v[x] = name(v[x])
                    for x in EXPRS.get(k, ()):
                        v[x] = new["ie"][v[x]]
                put({k: v}, "ie", i)
                todo.pop()
            return new["ie"][top]

        def refs(d, what="decl"):
            d = dict(d)
            for k in NAMES[what]:
                if k[-1] == "*":
                    if isinstance(d.get(k[:-1]), list):
                        d[k[:-1]] = [name(x) for x in d[k[:-1]]]
                elif k in d:
                    d[k] = name(d[k])
            for k in EXPRS[what]:
                if k in d:
                    d[k] = expr(d[k])
            if "rules" in d:
                d["rules"] = [refs(x, "rule") for x in d["rules"]]
            return d

        for kind, d in self.decls:
            if kind == "inductive":
                d = {part: [refs(x) for x in d[part]] for part in d}
            else:
                d = refs(d)
            out.append(json.dumps({kind: d}, separators=(",", ":")))
        return "\n".join(out) + "\n"

    # ---- changes; each returns what it did, or None if there is nothing to change

    def declared(self, rng):
        """A name that some record declares."""
        kind, d = rng.choice(self.decls)
        if kind != "inductive":
            return d["name"]
        every = [x["name"] for part in ("types", "ctors", "recs") for x in d[part]]
        return rng.choice(every) if every else None

    def block(self, rng):
        at = [i for i, (k, _) in enumerate(self.decls) if k == "inductive"]
        if not at:
            return None, None
        i = rng.choice(at)
        b = {part: [dict(x) for x in v] for part, v in self.decls[i][1].items()}
        self.decls[i] = ("inductive", b)
        return i, b

    def called(self, pre, word):
        for i, r in self.names.items():
            if r and r.get("str") == {"pre": pre, "str": word}:
                return i
        return self.add(self.names, {"str": {"pre": pre, "str": word}})

    def c_move(self, rng):
        i, j = rng.randrange(len(self.decls)), rng.randrange(len(self.decls))
        d = self.decls.pop(i)
        self.decls.insert(j, d)
        return "record %d to place %d" % (i, j)

    def c_again(self, rng):
        i, j = rng.randrange(len(self.decls)), rng.randrange(len(self.decls) + 1)
        self.decls.insert(j, self.decls[i])
        return "record %d again at %d" % (i, j)

    def c_drop(self, rng):
        i = rng.randrange(len(self.decls))
        self.decls.pop(i)
        return "without record %d" % i if self.decls else None

    def c_word(self, rng):
        i = rng.choice([k for k in self.names if k])
        r = self.names[i]
        if "str" not in r:
            return None
        others = [x["str"]["str"] for x in self.names.values() if x and "str" in x]
        w = rng.choice(WORDS) if rng.random() < 0.6 else rng.choice(others)
        self.names[i] = {"str": {**r["str"], "str": w}}
        return "name %d %r becomes %r" % (i, r["str"]["str"], w)

    def c_new(self, rng):
        """A constant with a name that the kernel may want for its own."""
        there = [d for k, d in self.decls if k != "inductive" and "type" in d]
        if not there:
            return None
        like = dict(rng.choice(there))
        base = self.declared(rng)
        if base is None:
            return None
        how = rng.randrange(6)
        if how == 5:
            name = self.called(self.called(0, "_nested"), "x_1")
        elif how == 4:
            name = self.called(0, rng.choice(WORDS))
        else:
            name = self.called(base, rng.choice(("rec", "rec", "rec_1", "rec_2", "mk", "below")))
        kind = rng.choice(("axiom", "def"))
        if kind == "axiom" or "value" not in like:
            kind, d = "axiom", {"name": name, "levelParams": like["levelParams"], "type": like["type"], "isUnsafe": False}
        else:
            d = {"name": name, "levelParams": like["levelParams"], "type": like["type"], "value": like["value"], "hints": "abbrev",
                 "safety": rng.choice(("safe", "safe", "unsafe")), "all": [name]}
        j = rng.randrange(len(self.decls) + 1)
        self.decls.insert(j, (kind, d))
        return "new %s, name %d, at %d" % (kind, name, j)

    def c_recs(self, rng):
        i, b = self.block(rng)
        if b is None or not b["recs"]:
            return None
        how = rng.randrange(6)
        k = rng.randrange(len(b["recs"]))
        if how == 0:
            b["recs"] = []
        elif how == 1:
            b["recs"].pop(k)
        elif how == 2:
            b["recs"].insert(rng.randrange(len(b["recs"]) + 1), b["recs"][k])
        elif how == 3:
            j, c = self.block(rng)
            if j == i:
                return None
            c["recs"].append(b["recs"].pop(k))
            return "recursor %d of record %d into record %d" % (k, i, j)
        elif how == 4:
            r = b["recs"].pop(k)
            j = rng.randrange(len(self.decls) + 1)
            self.decls.insert(j, ("inductive", {"types": [], "ctors": [], "recs": [r]}))
            return "recursor %d of record %d in a record of its own at %d" % (k, i, j)
        else:
            rng.shuffle(b["recs"])
        return "recursors of record %d: change %d" % (i, how)

    def c_block(self, rng):
        i, b = self.block(rng)
        if b is None:
            return None
        part = rng.choice([p for p in ("types", "ctors", "recs") if b[p]] or [None])
        if part is None:
            return None
        k = rng.randrange(len(b[part]))
        x = b[part][k]
        how = rng.randrange(5)
        if how == 0:
            key = rng.choice([q for q in x if isinstance(x[q], bool)])
            x[key] = not x[key]
        elif how == 1:
            key = rng.choice([q for q in x if q.startswith("num") or q == "cidx"])
            x[key] = max(0, x[key] + rng.choice((-1, 1)))
        elif how == 2:
            key = rng.choice([q for q in ("all", "ctors", "levelParams") if q in x])
            l = list(x[key])
            if l and rng.random() < 0.5:
                l.pop(rng.randrange(len(l)))
            elif l and rng.random() < 0.5:
                l.append(rng.choice(l))
            else:
                l.append(self.declared(rng) or 0)
            x[key] = l
        elif how == 3:
            other = [y["type"] for kk, d in self.decls for y in ([d] if kk != "inductive" else d["types"] + d["ctors"] + d["recs"])]
            key = "type"
            x[key] = rng.choice(other)
        else:
            if part != "ctors":
                return None
            b[part].pop(k)
            key = "whole constructor"
        return "record %d, %s %d: %s" % (i, part, k, key)

    def c_join(self, rng):
        i, b = self.block(rng)
        j, c = self.block(rng)
        if b is None or i == j:
            return None
        for part in b:
            c[part] = c[part] + b[part]
        self.decls.pop(i)
        return "record %d joined with %d" % (i, j)

    def c_term(self, rng):
        i = rng.choice(list(self.exprs))
        r = self.exprs[i]
        (k,) = r
        if k == "const":
            n = self.declared(rng)
            if n is None:
                return None
            self.exprs[i] = {"const": {**r["const"], "name": n}}
        elif k == "bvar":
            self.exprs[i] = {"bvar": max(0, r["bvar"] + rng.choice((-1, 1)))}
        elif k == "app":
            self.exprs[i] = {"app": {"fn": r["app"]["fn"], "arg": r["app"]["fn"]}} if rng.random() < 0.3 else {"app": {"fn": r["app"]["arg"], "arg": r["app"]["fn"]}}
        elif k == "sort":
            self.exprs[i] = {"sort": rng.choice(list(self.levels))}
        else:
            return None
        return "term %d (%s)" % (i, k)

    def c_part(self, rng):
        """A part of a term becomes any other term that comes before it, or a new one."""
        at = [i for i, r in self.exprs.items() if next(iter(r)) in EXPRS]
        if not at:
            return None
        i = rng.choice(at)
        (k,) = r = self.exprs[i]
        part = rng.choice(EXPRS[k])
        before = [x for x in rng.sample(list(self.exprs), min(40, len(self.exprs))) if x < i]
        if rng.random() < 0.25 or not before:
            n = rng.choice((0, 1, 2, 5, 1 << 64))
            other = self.add(self.exprs, rng.choice(({"natVal": str(n)}, {"strVal": "ab"[:n % 3]}, {"bvar": n % 7}, {"sort": 0})))
        else:
            other = rng.choice(before)
        self.exprs[i] = {k: {**r[k], part: other}}
        return "term %d: %s becomes %d" % (i, part, other)

    def c_field(self, rng):
        """Another field, or of another structure."""
        at = [i for i, r in self.exprs.items() if "proj" in r]
        if not at:
            return None
        i = rng.choice(at)
        r = self.exprs[i]["proj"]
        new = {**r, "idx": max(0, r["idx"] + rng.choice((-1, 1, 2)))} if rng.random() < 0.6 else {**r, "typeName": self.declared(rng) or 0}
        self.exprs[i] = {"proj": new}
        return "projection %d" % i

    def c_whole(self, rng):
        """The type or the value of a record becomes any other term."""
        i = rng.randrange(len(self.decls))
        k, d = self.decls[i]
        if k == "inductive":
            return None
        part = rng.choice([p for p in ("type", "value") if p in d])
        self.decls[i] = (k, {**d, part: rng.choice(list(self.exprs))})
        return "%s of record %d" % (part, i)

    def c_mark(self, rng):
        """A mark around the type of a binder, and perhaps no constant or another one of that name."""
        at = [i for i, r in self.exprs.items() if "forallE" in r]
        if not at:
            return None
        i = rng.choice(at)
        r = self.exprs[i]["forallE"]
        name = self.called(0, rng.choice(("outParam", "semiOutParam")))
        c = self.add(self.exprs, {"const": {"name": name, "us": [rng.choice(list(self.levels))]}})
        a = self.add(self.exprs, {"app": {"fn": c, "arg": r["type"]}})
        self.exprs[i] = {"forallE": {**r, "type": a}}
        return "mark at term %d" % i

    CHANGES = (c_move, c_move, c_again, c_drop, c_word, c_word, c_new, c_new, c_recs, c_recs, c_recs, c_block, c_block, c_join, c_term, c_term,
               c_part, c_part, c_part, c_part, c_field, c_whole, c_mark)


def verdict(binary, path, env, seconds=4):
    q = subprocess.Popen([binary, "-v", "-j", "4", path], env=dict(os.environ, **env), stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    try:
        err = q.communicate(timeout=seconds)[1]
    except subprocess.TimeoutExpired:
        q.kill()
        q.communicate()
        return "time", 0
    at = err.find(b"of the accepted ones ")
    return q.returncode, int(err[at + 21:].split()[0]) if at >= 0 else 0


FILES = {}


def one(a):
    binary, path, seed, folder = a
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    rng = random.Random(seed)
    try:
        if path not in FILES:
            FILES[path] = File(path)
        f = FILES[path].copy()
        done = []
        for _ in range(rng.choice((0, 1, 1, 1, 2, 2, 3, 4))):
            what = rng.choice(File.CHANGES)(f, rng)
            if what:
                done.append(what)
            if not f.decls:
                return path, seed, None, 0, done
        text = f.text()
    except (KeyError, IndexError, ValueError, RecursionError, TypeError):
        return path, seed, None, 0, []
    p = os.path.join(folder, "e%d.ndjson" % os.getpid())
    with open(p, "w") as out:
        out.write(text)
    first, _ = verdict(binary, p, {"PLU_COLD": "0"})
    if first == "time":
        return path, seed, "time", 0, done
    ways = [BACKWARDS] + rng.sample(WAYS, 2)
    blocks = 0
    r = [first]
    for w in ways:
        v, n = verdict(binary, p, w, 40)   # one that stands on a wrong one may take all steps there are
        r.append(v)
        blocks += n
    late = r[1] == "time"
    if late:
        r[1] = first
    if len(set(r)) != 1 or first not in (0, 1, 2):
        keep = os.path.join(folder, "different-%d.ndjson" % seed)
        os.rename(p, keep)
        return path, seed, r, blocks, done + [str(ways), keep]
    return path, seed, "%s, but not in time from the last record to the first" % first if late else first, blocks, done


def main():
    binary, count = os.path.abspath(sys.argv[1]), int(sys.argv[2])
    rest = sys.argv[3:]
    jobs = int(rest.pop(0)) if rest and rest[0].isdigit() else os.cpu_count()
    seed = int(rest.pop(0)) if rest and rest[0].isdigit() else 0
    files = []
    for a in rest:
        files += [a] if os.path.isfile(a) else sorted(str(p) for p in Path(a).rglob("*.ndjson"))
    files = [f for f in files if os.path.getsize(f) < 200000]
    folder = tempfile.mkdtemp(prefix="early-")
    rng = random.Random(seed)
    seen, wrong, blocks = {}, 0, 0
    for p in sorted(FOUND.glob("*.ndjson")):
        for w in ({"PLU_COLD": "0"}, BACKWARDS) + WAYS:
            v, _ = verdict(binary, str(p), w, 40)
            if v != 1 and (w is not BACKWARDS or v != "time"):
                wrong += 1
                print("%s, %s: %s" % (p.name, w, v), flush=True)
    with Pool(jobs) as pool:
        work = ((binary, rng.choice(files), seed * 10000000 + k, folder) for k in range(count))
        for path, s, r, n, done in pool.imap_unordered(one, work, 16):
            blocks += n
            if isinstance(r, list):
                wrong += 1
                if wrong <= 20:
                    print("DIFFERENT %s seed %d: %s; %s" % (os.path.basename(path), s, r, "; ".join(done)), flush=True)
            else:
                seen[r] = seen.get(r, 0) + 1
    print("%d files, %d changed ones: %s; %d blocks accepted while reading; %d got different verdicts"
          % (len(files), count, ", ".join("%d times %s" % (n, v) for v, n in sorted(seen.items(), key=str)), blocks, wrong))
    if not wrong:
        for p in os.listdir(folder):
            os.unlink(os.path.join(folder, p))
        os.rmdir(folder)
    sys.exit(wrong != 0)


if __name__ == "__main__":
    main()
