#!/usr/bin/env python3
"""String literals that are made with themselves (format 3.1).

usage: literals.py BINARY [LEANCHECKER_4.37 [EXPORT]]

In format 3.1 a string literal stands for `String.ofList [Char.ofNat c1, ..]`.
So neither of these functions may contain one, nor anything that they call. If
String has no element, `String.ofList := fun l => "a"` would make one, and prove
False. Lean 4.37.1 accepts nine of these ten files.

EXPORT: a file of Lean 4.37 with its own String.ofList and Char.ofNat. The same
changes are made there as well (an idea of LeanOx's). Lean accepts all of them.
"""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from left_out import app, c, lam, pi, v
import lookalikes as look
from numerals import File as Export


class File(look.File):
    def term(self, t, scope=()):
        return self.row("strVal", t[1]) if t[0] == "text" else super().term(t, scope)


NAT, CHAR, STRING, A = c("Nat"), c("Char"), c("String"), ("text", "a")
CHARS = app(look.cl("List", look.LEVEL0), CHAR)


def make(of_list, elements=True, char=None, helper=None, late=False, use=A):
    f = File("3.1.0", {})
    f.block("Nat", look.TYPE, [("Nat.zero", NAT), ("Nat.succ", pi("n", NAT, NAT))], rec=True)
    of = app(look.cl("List", look.U), v("A"))
    f.block("List", pi("A", look.TYPEU, look.TYPEU), [("List.nil", pi("A", look.TYPEU, of)), (
        "List.cons", pi("A", look.TYPEU, pi("x", v("A"), pi("l", of, of))))], params=1, levels=True, rec=True)
    f.axiom("Char", look.TYPE)
    f.block("String", look.TYPE, [("String.mk", pi("l", CHARS, STRING))] if elements else [], one=elements)
    if helper and not late:
        f.define("helper", STRING, helper)
    if char:
        f.define("Char.ofNat", pi("n", NAT, CHAR), char)
    else:
        f.axiom("Char.ofNat", pi("n", NAT, CHAR))
    f.define("String.ofList", pi("l", CHARS, STRING), lam("l", CHARS, of_list))
    if helper and late:
        f.define("helper", STRING, helper)
    if use:
        f.define("s", STRING, use)
    return f.text()


CASES = [("no literal in them", 0, make(app(c("String.mk"), v("l")))),
         ("String.ofList is a literal", 1, make(A)),
         ("nothing else uses one", 1, make(A, use=None)),
         ("String is empty", 1, make(A, elements=False)),
         ("String is empty, nothing else uses one", 1, make(A, elements=False, use=None)),
         ("String.ofList calls what is a literal", 1, make(c("helper"), helper=A)),
         ("and that comes later in the file", 1, make(c("helper"), helper=A, late=True)),
         ("String is empty, by a call", 1, make(c("helper"), elements=False, helper=A)),
         ("String is empty, by a call of something later", 1, make(c("helper"), elements=False, helper=A, late=True)),
         ("Char.ofNat uses a literal", 1, make(app(c("String.mk"), v("l")), char=lam(
             "n", NAT, app(lam("s", STRING, app(c("Char.ofNat"), v("n"))), A)))),
         ("the literal is empty", 1, make(("text", ""), elements=False, use=("text", "")))]


def in_export(path):
    """(what, right or wrong, the text), with one of the two functions changed."""
    for target in (None, "String.ofList", "Char.ofNat"):
        for literal in ("a", "") if target else ("a",):
            for helper in ("", "before", "after") if target else ("",):
                f = Export(path)
                string = f.term(STRING)

                def row(kind, data):
                    i = f.number("term")
                    f.add({kind: data, "ie": i})
                    return i

                def define(name, value):
                    key = f.name(name)
                    f.add({"def": dict(name=key, type=string, value=value, all=[key], levelParams=[], hints="abbrev", safety="safe")})
                if target:
                    # the changed definition goes to the end, with all that comes after it
                    at = next(i for i, x in enumerate(f.lines) if x.startswith('{"def"') and json.loads(x)["def"]["name"] == f.names[target])
                    d = json.loads(f.lines[at])["def"]
                    behind = [x for x in f.lines[at + 1:] if not x.startswith(('{"in"', '{"il"', '{"ie"')) and '"ie":' not in x]
                    f.lines = f.lines[:at] + [x for x in f.lines[at + 1:] if x not in set(behind)]
                    if helper == "before":
                        define("our helper", row("strVal", literal))
                    s = row("const", dict(name=f.name("our helper"), us=[])) if helper else row("strVal", literal)
                    chars = next(json.loads(x)["forallE"]["type"] for x in f.lines if '"ie":%d' % d["type"] in x and json.loads(x).get("ie") == d["type"])
                    bind = lambda ty, body: row("lam", dict(type=ty, body=body, name=0, binderInfo="default"))
                    if target == "String.ofList":
                        d["value"] = bind(chars, s)
                    else:
                        d["value"] = bind(chars, row("app", dict(fn=bind(string, row("app", dict(fn=d["value"], arg=row("bvar", 1)))), arg=s)))
                    f.add({"def": d})
                    f.lines += behind
                    if helper == "after":
                        define("our helper", row("strVal", literal))
                define("our use", row("strVal", "use"))
                what = "%s is made with %s%s" % (target, repr(literal), helper and ", by a definition %s it" % helper) if target else "nothing changed"
                yield what, int(bool(target)), "\n".join(f.lines) + "\n"


def main():
    wrong = 0
    cases = CASES + ([("in the export: " + a, b, c) for a, b, c in in_export(sys.argv[3])] if len(sys.argv) > 3 else [])
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "t.ndjson")
        for what, want, text in cases:
            with open(path, "w") as f:
                f.write(text)
            r = [subprocess.run([sys.argv[1], "-j", "1", path], env=dict(os.environ, **env), capture_output=True).returncode
                 for env in ({}, {"PLU_BOTH": "1"}, {"PLU_FAST": "0"}, {"PLU_LARGE": "1"}, {"PLU_COLD": "1", "PLU_CHUNK": "300"})]
            bad = any(x != want and (x, want) != (2, 1) for x in r)
            wrong += bad
            lean = ""
            if len(sys.argv) > 2:
                lean = ", Lean %d" % subprocess.run([sys.argv[2], "--silent", "--from-export", path], capture_output=True).returncode
            print("%s %s: %s%s" % ("WRONG" if bad else "ok", what, r, lean))
    print("%d files, %d wrong" % (len(cases), wrong))
    sys.exit(wrong != 0)


if __name__ == "__main__":
    main()
