#!/usr/bin/env python3
"""Check both kernels on function iteration and list operations.

Run with python3 tests/reductions.py ./pluplu [path/to/leanchecker].
Each assertion has a companion that must be rejected.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def export(case, wrong):
    # Keep the original prelude up to the definition under test. Change
    # the specified definition without changing its name or type.
    source = Path(".data/arena/bad/perf/ite-taken-branch-bad.ndjson")
    omit = case.startswith("omit ")
    case = case.removeprefix("omit ")
    rows, names, terms = [], [""], []
    stop = case.removeprefix("replace ") if case.startswith("replace ") else "List.set"
    if case.startswith("elem"):
        stop = "BEq.beq"
    for line in source.open():
        r = json.loads(line)
        rows.append(r)
        if "in" in r:
            part = r.get("str", r.get("num"))
            names.append((names[part["pre"]] + "." + str(part.get("str", part.get("i")))).lstrip("."))
        if "ie" in r:
            terms.append(r)
        if "def" in r and names[r["def"]["name"]] == stop:
            if case.startswith("replace "):
                d = r["def"]
                if stop == "List.get":
                    rows[-1] = {"axiom": dict(name=d["name"], type=d["type"],
                                              levelParams=d["levelParams"], isUnsafe=False)}
                else:
                    # Return zero for length and leave the list unchanged for set and concat.
                    arity = {"List.length": 2, "List.concat": 3, "List.set": 4}[stop]
                    t = d["value"]
                    for _ in range(arity - 1):
                        t = terms[t]["lam"]["body"]
                    key = {"natVal": "0"} if arity == 2 else {"bvar": arity - 2}
                    terms[t]["lam"]["body"] = next(e["ie"] for e in terms[:t] if key.items() <= e.items())
            break
    if case == "size extending":
        saved = rows.pop()
        param = saved["def"]["levelParams"][0]
    if case.startswith("elem"):
        param = rows[-1]["def"]["levelParams"][0]
    one = next(r["il"] for r in rows if r.get("succ") == 0)

    def expr(**fields):
        t = dict(ie=len(terms), **fields)
        terms.append(t)
        rows.append(t)
        return t["ie"]

    def apply(f, *args):
        for a in args:
            f = expr(app=dict(fn=f, arg=a))
        return f

    def call(name, *args, us=()):
        return apply(expr(const=dict(name=names.index(name), us=us)), *args)

    def lit(n):
        return expr(natVal=str(n))

    def name(s):
        rows.append({"in": len(names), "str": dict(pre=0, str=s)})
        names.append(s)
        return len(names) - 1

    def binder(ty, body, kind="lam"):
        return expr(**{kind: dict(type=ty, body=body, name=0, binderInfo="default")})

    nat = call("Nat")
    result_type = nat
    if case == "size extending":
        # This set has the usual two cons equations, but adds a cell on
        # nil. Only an in-bounds update is known to preserve the length.
        u = next(r["il"] for r in rows if r.get("param") == param)
        level = next(r["il"] for r in rows if r.get("succ") == u)
        v = [expr(bvar=i) for i in range(9)]

        def list_of(i):
            return call("List", v[i], us=[u])

        def cons(i, head, tail):
            return call("List.cons", v[i], head, tail, us=[u])

        def result(i):
            return binder(nat, binder(v[i+1], list_of(i+2), "forallE"), "forallE")

        base = binder(nat, binder(v[2], cons(3, v[0], call("List.nil", v[3], us=[u]))))
        # From the inside out: value, index, recursive result, tail, head, list, type.
        zero = cons(6, v[0], v[3])
        succ = binder(nat, binder(list_of(7), cons(8, v[6], apply(v[4], v[1], v[2]))))
        at_index = call("Nat.rec", binder(nat, list_of(7)), zero, succ, v[1], us=[level])
        step = binder(v[1], binder(list_of(2), binder(result(3), binder(nat, binder(v[5], at_index)))))
        body = call("List.rec", v[1], binder(list_of(1), result(2)), base, step, v[0], us=[level, u])
        saved["def"]["value"] = binder(expr(sort=level), binder(list_of(0), body))
        rows.append(saved)

    if case.startswith("elem"):
        # Give List.elem its own implementation by List.rec. Even with
        # this familiar name, the exact equations have to be checked.
        u = next(r["il"] for r in rows if r.get("param") == param)
        level = next(r["il"] for r in rows if r.get("succ") == u)
        boolean, true, false = call("Bool"), call("Bool.true"), call("Bool.false")
        v = [expr(bvar=i) for i in range(7)]

        def list_of(i):
            return call("List", v[i], us=[u])

        # Inside the cons alternative the variables are, from the inside
        # out, the recursive result, tail, head, list, needle, instance, α.
        a, h = (v[2], v[4]) if case == "elem reversed" else (v[4], v[2])
        test = call("BEq.beq", v[6], v[5], a, h, us=[u])
        step = binder(v[3], binder(list_of(4), binder(boolean, call("Bool.or", test, v[0]))))
        base = true if case == "elem nil" else false
        body = call("List.rec", v[3], binder(list_of(3), boolean), base, step, v[0], us=[one, u])
        ty = boolean
        for domain in [list_of(2), v[1], call("BEq", v[0], us=[u]), expr(sort=level)]:
            ty = binder(domain, ty, "forallE")
            body = binder(domain, body)
        key = len(names)
        rows.append({"in": key, "str": dict(pre=names.index("List"), str="elem")})
        names.append("List.elem")
        rows.append({"def": dict(name=key, type=ty, value=body, all=[key], levelParams=[param],
                                 safety="safe", hints="abbrev")})

        # A BEq instance need not be symmetric. Looking for 6 must skip
        # the first element, 8 must miss, and reversing 8 <= 2 changes it.
        inst = call("BEq.mk", nat, call("Nat.ble"), us=[0])
        if case == "elem tail":
            # Two failed comparisons leave an unknown list to search.
            rows.append({"axiom": dict(type=call("List", nat, us=[0]), name=name("unknownTail"),
                                       levelParams=[], isUnsafe=False)})
            xs = call("unknownTail")
        else:
            xs = call("List.nil", nat, us=[0])
        tail = xs
        for x in [7, 2]:
            xs = call("List.cons", nat, lit(x), xs, us=[0])
        needle = 6 if case == "elem hit" else 8
        lhs = call("List.elem", nat, inst, lit(needle), xs, us=[0])
        result_type = boolean
        if case == "elem tail":
            rhs = true if wrong else call("List.elem", nat, inst, lit(needle), tail, us=[0])
        else:
            expected = case != "elem miss"
            rhs = true if expected != wrong else false
    elif case.startswith("rec "):
        # The same rule is applied to different fields, and the same
        # recursor to different motives, base cases and steps.
        x, y, z = (expr(bvar=i) for i in range(3))
        motive = binder(nat, nat)
        if case == "rec prefixes":
            def count(base, delta, n):
                step = binder(nat, binder(nat, call("Nat.add", x, lit(delta))))
                return call("Nat.rec", motive, lit(base), step, lit(n), us=[one])

            lhs = call("Nat.add", count(2, 3, 6), count(8, 7, 3))
            rhs = lit(31 if wrong else 49)
        elif case == "rec predecessor":
            # Demand just the predecessor. One result fits in a word and
            # the other is still a big numeral. Both use the same minor.
            step = binder(nat, binder(nat, y))

            def pred(n):
                return call("Nat.rec", motive, lit(1), step, lit(n), us=[one])

            lhs = call("Nat.add", pred(2**64), pred(2**64 + 2))
            rhs = lit(0 if wrong else 2**65)
        elif case == "rec fields":
            ty = call("List", nat, us=[0])
            xs = call("List.nil", nat, us=[0])
            for a in (7, 3, 5, 2):
                xs = call("List.cons", nat, lit(a), xs, us=[0])
            length = call("List.length", nat, y, us=[0])
            body = call("Nat.add", z, call("Nat.add", x, length))
            step = binder(nat, binder(ty, binder(nat, body)))
            lhs = call("List.rec", nat, binder(ty, nat), lit(4), step, xs, us=[one, 0])
            rhs = lit(21 if wrong else 27)
        elif case == "rec result":
            # The minor consumes both arguments and returns a function.
            fn = binder(nat, nat, "forallE")
            step = binder(nat, binder(fn, call("Nat.add", y)))
            lhs = call("Nat.rec", binder(nat, fn), binder(nat, x), step, lit(4), lit(3), us=[one])
            rhs = lit(7 if wrong else 6)
        elif case == "rec function":
            fn = binder(nat, nat, "forallE")
            body = apply(y, call("Nat.add", x, call("Nat.succ", z)))
            step = binder(nat, binder(fn, binder(nat, body)))
            lhs = call("Nat.rec", binder(nat, fn), binder(nat, x), step, lit(4), lit(3), us=[one])
            rhs = lit(9 if wrong else 13)
        else:
            result_type = binder(nat, nat, "forallE")
            step = binder(nat, binder(nat, call("Nat.succ", x)))
            lhs = binder(nat, call("Nat.rec", motive, x, step, lit(7), us=[one]))
            rhs = x
            for _ in range(6 if wrong else 7):
                rhs = call("Nat.succ", rhs)
            rhs = binder(nat, rhs)
    elif case.startswith("repeated "):
        # Reuse the exact same row for every step.
        def bind(value, rest, ty=nat):
            return expr(letE=dict(name=0, type=ty, value=value, body=rest, nondep=False))

        x, y = expr(bvar=0), expr(bvar=1)
        times = 5
        step = call("Nat.add", x, lit(1))
        start = 2
        if case == "repeated proof":
            # The first four inputs meet this bound even in the bad
            # case. Checking only the first one would miss the error.
            bound = lit(start + times - 1 - int(wrong))
            boolean, true = call("Bool"), call("Bool.true")
            proof = call("Eq", boolean, call("Nat.ble", x, bound), true, us=[one])
            step = apply(binder(proof, call("Nat.add", y, lit(1))),
                         call("Eq.refl", boolean, true, us=[one]))
        elif case == "repeated outer":
            step = call("Nat.add", y, x)
        elif case == "repeated def":
            step = call("Nat.add", x, x)
        # Keep both the first intermediate result and the last one.
        body = call("Nat.add", x, expr(bvar=times - 1))
        if case == "repeated annotation":
            # An unused last binding with the same body but a different
            # annotation still has to be checked.
            body = bind(step, lit(0), call("Bool") if wrong else nat)
        for _ in range(times):
            body = bind(step, body)
        lhs = bind(lit(start), body)
        if case == "repeated outer":
            lhs = bind(lit(1), lhs)
            expected = 3 + 21
        elif case == "repeated def":
            key = name("doubleChain")
            rows.append({"def": dict(name=key, type=nat, value=lhs, all=[key],
                                     levelParams=[], safety="safe", hints="abbrev")})
            lhs = call("doubleChain")
            expected = 4 + 64
        elif case == "repeated annotation":
            expected = 0
        else:
            expected = start + 1 + start + times
        bad_step = case in ("repeated proof", "repeated annotation")
        rhs = lit(expected + int(wrong and not bad_step))
    elif case.startswith("lets"):
        # The outermost value is just outside a block of 64 bindings.
        # In the last expression it is read under another binder as well.
        depth = 65
        current, first = expr(bvar=0), expr(bvar=depth - 1)
        inner = binder(nat, call("Nat.add", expr(bvar=depth), current))
        body = apply(inner, current)
        if case == "lets shared":
            body = call("Nat.add", first, body)
        for i in reversed(range(depth)):
            value = call("Nat.succ", current) if i else lit(9)
            body = expr(letE=dict(name=0, type=nat, value=value, body=body, nondep=False))
        key = name("chain")
        rows.append({"def": dict(name=key, type=nat, value=body, all=[key],
                                 levelParams=[], safety="safe", hints="abbrev")})
        lhs = call("chain")
        rhs = lit(9 + depth - 1 + (18 if case == "lets shared" else 9) + int(wrong))
    elif case.startswith("wrap"):
        # fun i h => f i (h + 1), repeated. Only the innermost
        # function determines whether the second argument can be dropped.
        h, i, f = (expr(bvar=j) for j in range(3))
        ty = binder(nat, binder(nat, nat, "forallE"), "forallE")
        step = call("Nat.add", h, lit(1))
        wrapper = binder(nat, binder(nat, apply(f, h if case == "wrap swap" else i, step)))
        wrap = binder(ty, wrapper)
        fn = binder(nat, binder(nat, h if case == "wrap read" else i))
        for _ in range(12):
            fn = apply(wrap, fn)
        if case == "wrap partial":
            half = apply(fn, lit(3))
            lhs = apply(binder(binder(nat, nat, "forallE"), apply(h, lit(7))), half)
        else:
            lhs = apply(fn, lit(3), lit(7))
        expected = {"wrap read": 19, "wrap swap": 18}.get(case, 3)
        rhs = lit((3 if expected != 3 else 19) if wrong else expected)
    elif case.startswith("unfold "):
        # Supply fewer, exactly as many, or more arguments than the
        # definition has leading lambdas. Argument order matters here.
        fn = binder(nat, nat, "forallE")
        y, x = expr(bvar=0), expr(bvar=1)
        key = name("combine")
        if case == "unfold extra":
            ty = binder(fn, fn, "forallE")
            body = binder(fn, y)
        else:
            ty = binder(nat, fn, "forallE")
            body = binder(nat, binder(nat, call("Nat.add", call("Nat.mul", x, lit(10)), y)))
        rows.append({"def": dict(name=key, type=ty, value=body, all=[key],
                                 levelParams=[], safety="safe", hints="abbrev")})
        if case == "unfold partial":
            lhs = call("combine", lit(5))
            rhs = binder(nat, call("Nat.add", lit(51 if wrong else 50), y))
            result_type = fn
        else:
            lhs = call("combine", call("Nat.add", lit(50)) if case == "unfold extra" else lit(5), lit(7))
            rhs = lit(75 if wrong else 57)
    elif case.startswith("iterate"):
        x, f = expr(bvar=0), expr(bvar=1)
        fn = binder(nat, nat, "forallE")
        offset = 2**63 if case == "iterate overflow" else 3
        step = apply(f, x)
        if case != "iterate once":
            step = apply(f, step)
        base = call("Nat.add", x, lit(offset))
        if case == "iterate dependent":
            base = call("Nat.add", x, x)
        if case == "iterate nonlinear":
            base = call("Nat.add", call("Nat.mul", x, x), lit(offset))
        rec = call("Nat.rec", binder(nat, fn), binder(nat, base),
                   binder(nat, binder(fn, binder(nat, step))), lit(2), lit(2), us=[one])
        expected = 2
        for _ in range(1 if case == "iterate once" else 4):
            if case == "iterate dependent":
                expected *= 2
            else:
                expected = (expected**2 if case == "iterate nonlinear" else expected) + offset
        lhs = rec
        # Try the wrapped sum, a constant offset guessed from f(0), or
        # the value computed by mistakenly doubling a single application.
        trap = {"iterate overflow": 2, "iterate dependent": 2, "iterate": 13}.get(case, 14)
        rhs = lit(trap if wrong else expected)
    else:
        def ls(op, *args):
            return call("List." + op, nat, *args, us=[0])

        xs = ls("cons", lit(7), ls("cons", lit(4), ls("nil")))
        if case == "size opaque":
            rows.append({"axiom": dict(type=call("List", nat, us=[0]), name=name("tail"),
                                       levelParams=[], isUnsafe=False)})
            tail = call("tail")
            lhs = ls("length", ls("cons", lit(3), ls("cons", lit(7), tail)))
            rhs = call("Nat.succ", ls("length", tail))
            if not wrong:
                rhs = call("Nat.succ", rhs)
        elif case.startswith("size "):
            # The first length warms the list, the second tests the update.
            # In one case evaluating the index itself replaces the stored length.
            index = lit(2)
            if case == "size nested":
                other = ls("length", ls("cons", lit(3), ls("nil")))
                index = call("Nat.sub", other, lit(1))
            ys = ls("set", xs, index, lit(9))
            lhs = call("Nat.add", ls("length", xs), ls("length", ys))
            expected = 5 if case == "size extending" else 4
            rhs = lit((4 if expected == 5 else 3) if wrong else expected)
        elif case.startswith("concat "):
            result_type = call("List", nat, us=[0])
            base = ls("nil")
            if case == "concat opaque":
                rows.append({"axiom": dict(type=result_type, name=name("tail"), levelParams=[], isUnsafe=False)})
                base = call("tail")
            prefix = [] if case == "concat empty" else [7, 4]
            lhs = base
            for x in reversed(prefix):
                lhs = ls("cons", lit(x), lhs)
            for x in (2, 3, 5):
                lhs = ls("concat", lhs, lit(x))
            rhs = base
            if case == "concat opaque":
                for x in (2, 3, 5):
                    rhs = ls("concat", rhs, lit(x))
            else:
                prefix += [2, 3, 5]
            if wrong:
                prefix.reverse()
            for x in reversed(prefix):
                rhs = ls("cons", lit(x), rhs)
        elif stop in ("List.set", "List.concat") and case.startswith("replace "):
            lhs = ls("set", xs, lit(1), lit(9)) if stop == "List.set" else ls("concat", ls("concat", xs, lit(8)), lit(9))
            rhs = xs if not wrong else ls("nil")
            result_type = call("List", nat, us=[0])
        elif stop == "List.length":
            lhs, rhs = ls("length", xs), lit(2 if wrong else 0)
        else:
            if case == "lists":
                xs = ls("set", ls("concat", xs, lit(5)), lit(1), lit(9))
            i = lit(1)
            n = ls("length", xs)
            rows.append({"axiom": dict(type=call("Nat.lt", i, n), name=name("bound"),
                                       levelParams=[], isUnsafe=False)})
            lhs = ls("get", xs, call("Fin.mk", n, i, call("bound")))
            rhs = lit(4) if wrong else (lhs if stop == "List.get" else lit(9))

    ty = call("Eq", result_type, lhs, rhs, us=[one])
    val = call("Eq.refl", result_type, rhs, us=[one])
    key = name("reductionTest")
    rows.append({"thm": dict(name=key, type=ty, value=val, levelParams=[], all=[key])})
    if omit:
        # Keep the definitions that unfold through Nat.below and List.below.
        # A stuck recursor there used to turn into an invalid projection.
        missing = {"Nat.rec", "List.rec", "Bool.rec", "Decidable.rec"}
        for row in rows:
            block = row.get("inductive")
            if block and len(block["recs"]) == 1:
                head = names[block["recs"][0]["name"]]
                if head in missing:
                    block["recs"] = []
                    missing.remove(head)
        assert not missing
    return "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows)


def main():
    env = {k: v for k, v in os.environ.items() if not k.startswith("PLU_")}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for case in ("iterate", "iterate nonlinear", "iterate dependent", "iterate once", "iterate overflow",
                     "rec prefixes", "rec predecessor", "rec fields", "rec function", "rec result", "rec local",
                     "omit rec prefixes", "omit rec fields",
                     "lets nested", "lets shared",
                     "repeated add", "repeated proof", "repeated outer", "repeated def", "repeated annotation",
                     "unfold partial", "unfold all", "unfold extra",
                     "wrap ignore", "wrap read", "wrap swap", "wrap partial",
                     "size nested", "size outside", "size extending", "size opaque",
                     "concat empty", "concat nonempty", "concat opaque",
                     "lists", "elem hit", "elem miss", "elem nil", "elem reversed", "elem tail",
                     "replace List.length", "replace List.set", "replace List.concat", "replace List.get"):
            for wrong in (False, True):
                path.write_text(export(case, wrong))
                commands = [[sys.argv[1], "-v", "-j", "1", path]]
                if len(sys.argv) > 2:
                    commands.insert(0, [sys.argv[2], "--silent", "--from-export", path])
                for cmd in commands:
                    p = subprocess.run(cmd, env=dict(env, PLU_BOTH="1"), text=True, capture_output=True, timeout=30)
                    if p.returncode != int(wrong) or ("-v" in cmd and " 0 disagreements," not in p.stderr):
                        raise SystemExit(f"{case} {wrong=} {cmd} got {p.returncode}\n{p.stdout}\n{p.stderr}")
                    if case.startswith("elem") and "-v" in cmd:
                        admitted = case in ("elem hit", "elem miss", "elem tail")
                        if (" listElem" in p.stderr) != admitted:
                            raise SystemExit(f"{case} admission mismatch\n{p.stderr}")
                    if case.startswith("repeated ") and not wrong and "-v" in cmd and " 0 given up" not in p.stderr:
                        raise SystemExit(f"{case} unexpected fallback\n{p.stderr}")
                    if case.startswith("size") and "-v" in cmd and " listSet" not in p.stderr:
                        raise SystemExit(f"{case} set equations failed\n{p.stderr}")
                print("ok", case, wrong, flush=True)


if __name__ == "__main__":
    main()
