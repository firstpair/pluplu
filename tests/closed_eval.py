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


def probes(source, stop, replace=None):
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
            if replace == "List.getD" and names[d["name"]] == replace:
                # A getD with the same type that always returns its last argument.
                last = d["value"]
                for _ in range(3):
                    last = terms[last]["lam"]["body"]
                terms[last]["lam"]["body"] = next(t["ie"] for t in terms if t.get("bvar") == 0)
            if replace == GET and names[d["name"]] == replace:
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
    return rows, one, call, lit, declare


def decision(index, expected, result, forged=False, overflow=False, get_d=False):
    source = "magma-string-n4" if get_d else "magma-list-deep-n21"
    stop = "List.getD" if get_d else "instInhabitedNat"
    replace = ("List.getD" if get_d else GET) if forged else None
    rows, one, call, lit, declare = probes(source, stop, replace)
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


def arithmetic(wrong):
    rows, one, call, lit, declare = probes("gf3-matrix-product", "Nat.pow")
    boolean, true = call("Bool"), call("Bool.true")

    def check(test, expected=True):
        prop = call("Eq", boolean, test, true, us=[one])
        result = call("Decidable.decide", prop, call("instDecidableEqBool", test, true))
        want = true if expected else call("Bool.false")
        declare("natProbe" + str(len(rows)), call("Eq", boolean, result, want, us=[one]),
                call("Eq.refl", boolean, want, us=[one]))

    a, b = 2**128 + 2**71 + 13, 2**65 + 11
    for op, x, y, z in [
        ("add", 2**32 - 1, 1, 2**32), ("mul", 2**32 - 1, 2**32 - 1, (2**32 - 1)**2),
        ("sub", b, a, 0), ("add", a, b, a+b), ("sub", a, b, a-b), ("mul", a, b, a*b),
        ("div", a, b, a//b), ("mod", a, b, a%b), ("div", a, 0, 0), ("mod", a, 0, a),
        ("land", a, b, a&b), ("lor", a, b, a|b), ("xor", a, b, a^b),
        ("pow", 3, 81, 3**81), ("pow", 0, 0, 1),
        ("shiftRight", 7, 32, 0), ("shiftLeft", a, 63, a << 63),
        ("shiftRight", a, 65, a >> 65), ("shiftRight", a, 2**32, 0),
    ]:
        check(call("Nat.beq", call("Nat." + op, lit(x), lit(y)), lit(z)))
    check(call("Nat.ble", lit(a), lit(b)), False)
    check(call("Nat.ble", lit(b), lit(a)))
    # A shift used on the left, on the right and on both sides of a mask.
    shifted = call("Nat.shiftRight", lit(a), lit(63))
    for x, y, z in [(shifted, lit(b), (a >> 63) & b),
                    (lit(15), shifted, (a >> 63) & 15),
                    (shifted, shifted, a >> 63),
                    (shifted, call("Nat.shiftRight", lit(b), lit(3)), (a >> 63) & (b >> 3))]:
        check(call("Nat.beq", call("Nat.land", x, y), lit(z)))
    # Cross the small numeral boundary and the 32-bit shift-count limit.
    for k in [0, 32, 33, 34, 2**32 - 1]:
        check(call("Nat.beq", call("Nat.shiftRight", shifted, lit(k)), lit((a >> 63) >> k)))
    # Picking one bit per 600-bit block and multiplying by a block
    # of ones fills the original blocks again.
    block, ones = 2**600 - 1, 2**10800 - 1
    shifted = call("Nat.shiftRight", call("Nat.shiftLeft", lit(ones), lit(17)), lit(17))
    column = call("Nat.land", shifted, lit(ones // block))
    check(call("Nat.beq", call("Nat.mul", column, lit(block)), lit(ones)))
    for x in [2**32 - 1, 2**64 - 1, a]:
        succ = call("Nat.succ", lit(x))
        # strictN reassembles a numeral from the fields of its constructor.
        strict = call("Gf3Bench.strictN", succ, call("id", call("Nat"), us=[one]))
        check(call("Nat.beq", strict, lit(x+1)))

    # Keep a computed left operand live across repeated collections on
    # the right. Dropping the high limbs would also give the wrong verdict.
    left = call("Nat.shiftRight", call("Nat.add", lit(2*a-1), lit(2)), lit(1))
    right = lit(a if not wrong else a % 2**64)
    for _ in range(80):
        shifted = call("Nat.shiftLeft", right, lit(2_000_000))
        right = call("Nat.shiftRight", shifted, lit(2_000_000))
    check(call("Nat.beq", left, right))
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

        for wrong in [False, True]:
            rows = arithmetic(wrong)
            path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows))
            compare(int(wrong))
            print(f"ok large arithmetic {wrong=}")

        # Include the empty tail, a replacement definition, and a sum
        # that must not wrap around to 2.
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
                        ("perf/gf3-matrix-product", 1_000_000),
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
