#!/usr/bin/env python3
"""Regression checks for closed decisions and addition with literal offsets.

Run with python3 tests/closed_eval.py ./pluplu [path/to/leanchecker].
Uses the Arena data under .data/arena/good.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


GOOD = Path(".data/arena/good")
GET = "List.get!Internal"


def decision(index, expected, result, forged=False, overflow=False, get_d=False):
    source = "magma-string-n4" if get_d else "magma-list-deep-n21"
    stop = "List.getD" if get_d else "instInhabitedNat"
    rows, names, terms = [], [""], []
    for line in (GOOD / f"perf/{source}.ndjson").read_text().splitlines():
        row = json.loads(line)
        rows.append(row)
        if "in" in row:
            n = row.get("str", row.get("num"))
            part = str(n.get("str", n.get("i")))
            names.append((names[n["pre"]] + "." + part).lstrip("."))
        if "ie" in row:
            terms.append(row)
        if "def" in row:
            d = row["def"]
            if forged and get_d and names[d["name"]] == "List.getD":
                # A getD with the same type that always returns its last argument.
                last = d["value"]
                for _ in range(3):
                    last = terms[last]["lam"]["body"]
                terms[last]["lam"]["body"] = next(t["ie"] for t in terms if t.get("bvar") == 0)
            if forged and not get_d and names[d["name"]] == GET:
                # Same type and name, but always return the instance's default.
                body = d["value"]
                for _ in range(4):
                    body = terms[body]["lam"]["body"]
                inst = next(t["ie"] for t in terms if t.get("bvar") == 2)
                terms[body].clear()
                terms[body].update(ie=body, proj=dict(idx=0, struct=inst, typeName=names.index("Inhabited")))
            if names[d["name"]] == stop:
                break

    def expr(**fields):
        term = dict(ie=len(terms), **fields)
        terms.append(term)
        rows.append(term)
        return term["ie"]

    def call(name, *args, us=()):
        f = expr(const=dict(name=names.index(name), us=us))
        for a in args:
            f = expr(app=dict(fn=f, arg=a))
        return f

    def lit(n):
        return expr(natVal=str(n))

    def declare(name, ty, body):
        key = len(names)
        names.append(name)
        rows.append({"in": key, "str": dict(pre=0, str=name)})
        rows.append({"def": dict(name=key, type=ty, value=body, all=[key],
                                 levelParams=[], safety="safe", hints="abbrev")})

    one = next(row["il"] for row in rows if row.get("succ") == 0)
    nat = call("Nat")
    xs = call("List.nil", nat, us=[0])
    for a in (7, 3):
        xs = call("List.cons", nat, lit(a), xs, us=[0])
    if get_d:
        item = call("List.getD", nat, xs, lit(index), lit(11), us=[0])
    else:
        item = call(GET, nat, call("instInhabitedNat"), xs, lit(index), us=[0])
    if overflow:
        item = call("Nat.add", item, lit(2**32 - 1))
    declare("lookupProbe", nat, item)
    a, b = call("lookupProbe"), lit(expected)
    if get_d:
        test = call("Nat.beq", a, b)
    else:
        prop = call("Eq", nat, a, b, us=[one])
        test = call("Decidable.decide", prop, call("Nat.decEq", a, b))
    want = call("Bool.true" if result else "Bool.false")
    declare("decisionProbe", call("Eq", call("Bool"), test, want, us=[one]),
            call("Eq.refl", call("Bool"), want, us=[one]))
    return rows


def main():
    binary = sys.argv[1] if len(sys.argv) > 1 else "./pluplu"
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}

    def run(cmd, want, **settings):
        p = subprocess.run(cmd, env=dict(env, **settings), capture_output=True, text=True, timeout=90)
        if p.returncode != want:
            raise SystemExit(f"{cmd} expected {want}, got {p.returncode}\n{p.stderr}")
        return p.stderr

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"

        def compare(want):
            if len(sys.argv) > 2:
                run([sys.argv[2], "--silent", "--from-export", path], want)
            log = run([binary, "-v", "-j", "1", path], want, PLU_BOTH="1")
            if " 0 disagreements," not in log:
                raise SystemExit(log)
            return log

        # Include the empty tail, a replacement definition, and a sum that
        # must fall back rather than wrap around to 2.
        for index, expected, actual, forged, overflow in [
            (0, 3, True, False, False), (1, 3, False, False, False),
            (2, 0, True, False, False), (1, 7, True, False, False),
            (0, 3, False, True, False), (0, 2, False, False, True),
        ]:
            for result in (True, False):
                rows = decision(index, expected, result, forged, overflow)
                path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))
                log = compare(int(result != actual))
                if ("listGet" in log.replace(";", " ").split()) == forged:
                    raise SystemExit(log)
                print(f"ok decision {index=} {expected=} {result=} {forged=} {overflow=}")

        for index, expected, forged in [(0, 3, False), (1, 7, False), (2, 11, False), (0, 11, True)]:
            for result in (True, False):
                rows = decision(index, expected, result, forged=forged, get_d=True)
                path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))
                log = compare(int(not result))
                if ("listGetD" in log.replace(";", " ").split()) == forged:
                    raise SystemExit(log)
                print(f"ok getD {index=} {expected=} {result=} {forged=}")

        # Keep the offsets small enough for both reference checkers.
        original = (GOOD / "other/nat-lit-offset.ndjson").read_text()
        for k, m in [(4, 3), (4, 2), (1, 0), (0, 1)]:
            path.write_text(original.replace(str(2**64), str(k)).replace(str(2**64 - 1), str(m)))
            compare(int(k != m + 1))
            print(f"ok offset {k=} {m=}")

    # Bound work rather than elapsed time. A retry in the reference kernel
    # could otherwise hide a lost shortcut.
    for case, steps in [("perf/magma-list-deep-n36", 3_000_000),
                        ("perf/magma-list-pair-n21", 50_000),
                        ("perf/magma-list-pair-n7", 50_000),
                        ("other/nat-lit-offset", 50_000),
                        ("perf/unfold-before-literal-fallback", 50_000)]:
        path = GOOD / (case + ".ndjson")
        log = run([binary, "-v", "-j", "1", path], 0,
                  PLU_STEPS=str(steps), PLU_VALUE_CAP="250000")
        if "accepted, 0 given up" not in log:
            raise SystemExit(f"{case} missed its budget\n{log}")
        print("ok", case)


if __name__ == "__main__":
    main()
