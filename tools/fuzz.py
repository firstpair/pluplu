#!/usr/bin/env python3
"""Mutation fuzzing of the fast kernel against the reference kernel, and of both
against Lean.

Each mutant is a seed export with one line changed: another argument, another
variable, another universe, another field. Some have a line changed that was
written for an inductive block, and the block no longer states its recursors:
otherwise the comparison with those would find nearly every fault, and hide
whether typing the constructors does. Others have their records in another
order, a declaration that mentions itself, or a block in two records. The
checker runs with PLU_BOTH=1, so every declaration goes to both kernels; the
fast kernel accepting what the reference kernel rejects ends the run with exit
code 3. Those mutants, and any that crash the checker or run past the timeout,
are kept in --out. A fault that both kernels share shows only with --oracle, a
leanchecker of the release that the seeds are from: then those are kept as well
whose verdict is not Lean's.

  tools/fuzz.py --bin build/pluplu-clang --out DIR --count 2000 [--oracle LEANCHECKER] SEED.ndjson...
"""
import argparse
import concurrent.futures
import json
import os
import random
import re
import subprocess
import sys


def load_seed(path):
    raw = open(path, "rb").read().split(b"\n")
    if raw and raw[-1] == b"":
        raw.pop()
    exprs = []       # (line index, expression id)
    decls = []       # (line index, expressions defined before)
    blocks = []      # (line index, first of exprs after the declaration before it, first after it)
    since = 0
    names_declared = []
    nlevels = 1
    nexprs = 0
    for i, ln in enumerate(raw):
        if ln.startswith(b'{"meta"'):
            continue
        if b'"ie":' in ln:
            obj = json.loads(ln)
            if "ie" in obj:
                exprs.append((i, obj["ie"]))
                nexprs = max(nexprs, obj["ie"] + 1)
                continue
        if b'"il":' in ln:
            nlevels += 1
            continue
        if b'"in":' in ln and (b'"str":{' in ln or b'"num":{' in ln):
            continue
        obj = json.loads(ln)
        for kind in ("def", "thm", "opaque", "axiom", "quot", "inductive"):
            if kind in obj:
                decls.append((i, nexprs, nlevels))
                d = obj[kind]
                if kind == "inductive" and len(exprs) > since:
                    blocks.append((i, since, len(exprs)))
                since = len(exprs)
                if kind == "inductive":
                    for part in ("types", "ctors", "recs"):
                        for x in d[part]:
                            names_declared.append((i, x["name"]))
                else:
                    names_declared.append((i, d["name"]))
    return {"path": path, "raw": raw, "exprs": exprs, "decls": decls, "blocks": blocks, "names": names_declared}


def dump(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True, ensure_ascii=False).encode("utf-8")


def near(rng, ie):
    """An expression id below ie: mostly a neighbour."""
    if ie == 0:
        return 0
    if rng.random() < 0.7:
        return max(0, ie - rng.randint(1, 24))
    return rng.randrange(ie)


def mutate_expr(rng, seed, line, ie):
    obj = json.loads(seed["raw"][line])
    what = None
    if "app" in obj:
        a = obj["app"]
        r = rng.random()
        if r < 0.45:
            a["arg"] = near(rng, ie)
            what = "app arg"
        elif r < 0.75:
            a["fn"] = near(rng, ie)
            what = "app fn"
        else:
            a["fn"], a["arg"] = a["arg"], a["fn"]
            what = "app swap"
    elif "bvar" in obj:
        obj["bvar"] = max(0, obj["bvar"] + rng.choice([-2, -1, 1, 1, 2, 3]))
        what = "bvar"
    elif "sort" in obj:
        obj["sort"] = rng.randrange(0, max(1, obj["sort"] + 3))
        what = "sort"
    elif "const" in obj:
        c = obj["const"]
        r = rng.random()
        before = [n for (i, n) in seed["names"] if i < line]
        if r < 0.5 and before:
            c["name"] = rng.choice(before[-40:] if rng.random() < 0.6 else before)
            what = "const name"
        elif r < 0.56:
            own = next((n for (i, n) in seed["names"] if i > line), None)
            if own is not None:
                c["name"] = own
            what = "const names the declaration it is in"
        elif c["us"] and r < 0.85:
            k = rng.randrange(len(c["us"]))
            c["us"][k] = max(0, c["us"][k] + rng.choice([-2, -1, 1, 2]))
            what = "const level"
        elif c["us"] and rng.random() < 0.5:
            c["us"].pop()
            what = "const drop level"
        else:
            c["us"].append(0)
            what = "const add level"
    elif "forallE" in obj or "lam" in obj:
        k = "forallE" if "forallE" in obj else "lam"
        b = obj[k]
        r = rng.random()
        if r < 0.35:
            b["type"] = near(rng, ie)
            what = k + " type"
        elif r < 0.7:
            b["body"] = near(rng, ie)
            what = k + " body"
        elif r < 0.85:
            b["type"], b["body"] = b["body"], b["type"]
            what = k + " swap"
        else:
            other = "lam" if k == "forallE" else "forallE"
            obj[other] = obj.pop(k)
            what = k + " to " + other
    elif "letE" in obj:
        b = obj["letE"]
        k = rng.choice(["type", "value", "body"])
        b[k] = near(rng, ie)
        what = "let " + k
    elif "proj" in obj:
        b = obj["proj"]
        r = rng.random()
        if r < 0.5:
            b["idx"] = max(0, b["idx"] + rng.choice([-1, 1, 2]))
            what = "proj idx"
        elif r < 0.8:
            b["struct"] = near(rng, ie)
            what = "proj struct"
        else:
            before = [n for (i, n) in seed["names"] if i < line]
            if before:
                b["typeName"] = rng.choice(before)
            what = "proj type"
    elif "natVal" in obj:
        v = int(obj["natVal"])
        obj["natVal"] = str(max(0, v + rng.choice([-1, 1, 2, 255, 2**64])))
        what = "nat literal"
    elif "strVal" in obj:
        obj["strVal"] = obj["strVal"] + rng.choice(["a", "", "é"]) if rng.random() < 0.5 else obj["strVal"][:-1]
        what = "string literal"
    elif "mdata" in obj:
        obj["mdata"]["expr"] = near(rng, ie)
        what = "mdata"
    else:
        return None
    return line, dump(obj), "expr %d: %s" % (ie, what)


def mutate_decl(rng, seed, line, nexprs, nlevels):
    obj = json.loads(seed["raw"][line])
    kind = next(k for k in ("def", "thm", "opaque", "axiom", "quot", "inductive") if k in obj)
    d = obj[kind]
    what = None
    if kind == "inductive":
        part = rng.choice(["types", "ctors", "recs"])
        if not d[part]:
            return None
        x = rng.choice(d[part])
        keys = [k for k in x if isinstance(x[k], (bool, int)) and k not in ("name", "induct")]
        if part == "recs" and x.get("rules") and rng.random() < 0.4:
            r = rng.choice(x["rules"])
            k = rng.choice(["nfields", "rhs"])
            r[k] = max(0, r[k] + rng.choice([-1, 1])) if k == "nfields" else rng.randrange(max(1, nexprs))
            what = "rule " + k
        elif keys:
            k = rng.choice(keys)
            if isinstance(x[k], bool):
                x[k] = not x[k]
            elif k == "type":
                x[k] = rng.randrange(max(1, nexprs))
            else:
                x[k] = max(0, x[k] + rng.choice([-1, 1]))
            what = "%s %s" % (part, k)
        else:
            return None
    else:
        r = rng.random()
        if r < 0.3 and nexprs:
            d["type"] = rng.randrange(nexprs) if rng.random() < 0.5 else max(0, d["type"] - rng.randint(1, 8))
            what = "type"
        elif r < 0.6 and "value" in d and nexprs:
            d["value"] = rng.randrange(nexprs) if rng.random() < 0.5 else max(0, d["value"] - rng.randint(1, 8))
            what = "value"
        elif r < 0.75 and "value" in d:
            d["type"], d["value"] = d["value"], d["type"]
            what = "type and value swapped"
        elif r < 0.9 and "levelParams" in d:
            lp = d["levelParams"]
            if lp and rng.random() < 0.5:
                lp.pop()
                what = "drop level param"
            elif lp:
                lp.append(lp[0])
                what = "duplicate level param"
            else:
                return None
        elif kind in ("def", "thm") and "value" in d:
            other = "thm" if kind == "def" else "def"
            nd = dict(d)
            if other == "thm":
                nd.pop("hints", None)
                nd.pop("safety", None)
            else:
                nd["hints"] = "opaque"
                nd["safety"] = "safe"
            obj = {other: nd}
            what = "%s to %s" % (kind, other)
        else:
            return None
    return line, dump(obj), "decl line %d (%s): %s" % (line + 1, kind, what)


def mutate_block(rng, seed):
    line, lo, hi = rng.choice(seed["blocks"])
    m = mutate_expr(rng, seed, *seed["exprs"][rng.randrange(lo, hi)])
    if not m or m[1] == seed["raw"][m[0]]:
        return None
    obj = json.loads(seed["raw"][line])
    obj["inductive"]["recs"] = []
    return {m[0]: m[1], line: dump(obj)}, "for the block in line %d: %s" % (line + 1, m[2])


def split_block(rng, seed):
    """An inductive block in two records, where it had several types."""
    line = rng.choice(seed["blocks"])[0]
    d = json.loads(seed["raw"][line])["inductive"]
    if len(d["types"]) < 2:
        return None
    first = {t["name"] for t in d["types"][:rng.randrange(1, len(d["types"]))]}
    count = len(first)
    parts = []
    for one in (True, False):
        parts.append(dump({"inductive": dict(
            d, types=[t for t in d["types"] if (t["name"] in first) == one],
            ctors=[c for c in d["ctors"] if (c["induct"] in first) == one],
            recs=[r for k, r in enumerate(d["recs"]) if (k < count) == one])}))
    if rng.random() < 0.5:
        parts.reverse()
    return {line: b"\n".join(parts)}, "block in line %d in two records" % (line + 1), None


def move_record(rng, seed):
    """A record further down, so that others may come before what they need."""
    if len(seed["decls"]) < 2:
        return None
    k = rng.randrange(len(seed["decls"]) - 1)
    most = len(seed["decls"]) - 1 - k
    to = k + rng.randint(1, min(most, rng.choice([1, 3, 30, most])))
    line, after = seed["decls"][k][0], seed["decls"][to][0]
    return {}, "record in line %d moved behind line %d" % (line + 1, after + 1), (line, after)


def make_mutant(rng, seed):
    """The lines to change, what was done, and a line to move behind another."""
    for _ in range(50):
        r = rng.random()
        if r < 0.05:
            m = move_record(rng, seed)
            if m:
                if rng.random() < 0.5:   # and something else
                    line, ie = rng.choice(seed["exprs"])
                    e = mutate_expr(rng, seed, line, ie)
                    if e:
                        return {e[0]: e[1]}, m[1] + ", " + e[2], m[2]
                return m
            continue
        if seed["blocks"] and r < 0.07:
            m = split_block(rng, seed)
            if m:
                return m
            continue
        if seed["blocks"] and rng.random() < 0.25:
            m = mutate_block(rng, seed)
            if m:
                return m + (None,)
            continue
        if seed["decls"] and rng.random() < 0.12:
            line, nexprs, nlevels = rng.choice(seed["decls"])
            m = mutate_decl(rng, seed, line, nexprs, nlevels)
        else:
            line, ie = rng.choice(seed["exprs"])
            m = mutate_expr(rng, seed, line, ie)
        if m and m[1] != seed["raw"][m[0]]:
            return {m[0]: m[1]}, m[2], None
    return None


def write_mutant(path, seed, changes=None, move=None):
    lines = [(changes or {}).get(i, ln) for i, ln in enumerate(seed["raw"])]
    if move:
        lines.insert(move[1], lines.pop(move[0]))   # behind it, since one before it is gone
    with open(path, "wb") as f:
        f.write(b"\n".join(lines))
        f.write(b"\n")


# What the checker says at the end if it knows PLU_BOTH and has read the file.
BOTH = re.compile(r"^both: (\d+) records, (\d+) accepted by the fast kernel, (\d+) by both, (\d+) given up by the "
                  r"fast kernel and accepted, (\d+) rejected, (\d+) skipped, (\d+) undecided, (\d+) disagreements", re.M)
FIELDS = ("records", "fast", "both", "given up", "rejected", "skipped", "undecided", "disagreements")


def run(cmd, env, timeout):
    try:
        p = subprocess.run(cmd, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, p.stderr.decode("utf-8", "replace")[-4000:]
    except subprocess.TimeoutExpired:
        return "timeout", ""


def run_one(args):
    binary, oracle, path, timeout, jobs = args
    # Nothing that is set outside may switch off what is to be compared.
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    code, err = run([binary, "-j", str(jobs), path], dict(env, PLU_FAST="1", PLU_BOTH="1"), timeout)
    said = BOTH.search(err)
    lean = run([oracle, "--silent", "--from-export", path], env, timeout)[0] if oracle else None
    return code, err, dict(zip(FIELDS, map(int, said.groups()))) if said else None, lean


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--count", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--parallel", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=30)
    ap.add_argument("--oracle", help="leanchecker of the seeds' release")
    ap.add_argument("seeds", nargs="+")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    work = os.path.join(a.out, "work")
    os.makedirs(work, exist_ok=True)
    rng = random.Random(a.seed)
    seeds = [load_seed(p) for p in a.seeds]
    # As they are, the seeds have to go through both kernels without a fault.
    fast = 0
    for seed in seeds:
        path = os.path.join(work, "seed.ndjson")
        write_mutant(path, seed)
        code, err, both, lean = run_one((a.bin, a.oracle, path, a.timeout, 1))
        if code != 0 or not both or lean not in (None, 0, "timeout"):
            sys.exit("%s should be accepted by both kernels: exit %s, Lean %s\n%s" % (seed["path"], code, lean, err))
        fast += both["fast"]
        seed["oracle"] = a.oracle if lean == 0 else None
        if lean == "timeout":
            print("Lean takes too long for %s, whose mutants it does not judge" % seed["path"], flush=True)
    if not fast:
        sys.exit("the fast kernel has checked nothing")
    print("%d seeds, %d records checked by both kernels" % (len(seeds), fast), flush=True)
    counts = {}
    totals = dict.fromkeys(FIELDS, 0)
    unread = 0       # rejected by the reader
    kept = 0
    done = 0
    batch = a.parallel * 8
    with concurrent.futures.ThreadPoolExecutor(a.parallel) as pool:
        while done < a.count:
            jobs = []
            for k in range(min(batch, a.count - done)):
                seed = rng.choice(seeds)
                m = make_mutant(rng, seed)
                if not m:
                    continue
                changes, what, move = m
                path = os.path.join(work, "m%d.ndjson" % k)
                write_mutant(path, seed, changes, move)
                jobs.append((path, seed["path"], what, seed["oracle"]))
            results = list(pool.map(run_one, [(a.bin, j[3], j[0], a.timeout, 1) for j in jobs]))
            for (path, seed_path, what, _), (code, err, both, lean) in zip(jobs, results):
                done += 1
                counts[code] = counts.get(code, 0) + 1
                unread += both is None and code == 1
                for k in totals:
                    totals[k] += both[k] if both else 0
                interesting = code not in (0, 1, 2) or (code == 0 and not both)
                if lean in (0, 1) and code in (0, 1) and lean != code:
                    interesting = True
                    code = "%d-lean-%d" % (code, lean)
                if interesting:
                    kept += 1
                    name = "finding-%d-%s-%d.ndjson" % (a.seed, str(code), kept)
                    os.replace(path, os.path.join(a.out, name))
                    with open(os.path.join(a.out, name + ".txt"), "w") as f:
                        f.write("seed %s\nmutation %s\nexit %s\n%s\n" % (seed_path, what, code, err))
                    print("FINDING exit %s: %s: %s -> %s" % (code, os.path.basename(seed_path), what, name), flush=True)
            print("%d done: %s; %d rejected by the reader; %s" % (
                done, " ".join("%s=%d" % (k, v) for k, v in sorted(counts.items(), key=str)), unread,
                ", ".join("%d %s" % (totals[k], k) for k in FIELDS)), flush=True)
    return 1 if kept else 0


if __name__ == "__main__":
    sys.exit(main())
