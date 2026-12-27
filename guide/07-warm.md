# The line that had to stay

At 5:23 in the afternoon on December 26, Opus reported a successful test run. All 498 small Arena tests in our local suite had passed. Both kernels had agreed on Lean’s entire initial library. At 5:26, after reading the change again, Opus took the report back. At 5:50 we had a repair.

Here is what was tempting about the [change](https://github.com/firstpair/pluplu/commit/300d6f8bc780588f2ad6b61fcca60a4d7057fcc3). If a function is sitting right there with an argument, put the argument in and see what you get. Why build an object to remember that you owe yourself that little bit of work? On Mathlib the experiment created 12 percent fewer values.

Try it on this function.

```lean
def seven (_ : Nat) : Nat := 7
```

What is `seven true`?

If you said seven, you just did what our experimental kernel did. The function takes a natural number. We offered it a Boolean. The mistake disappears as soon as the function throws its argument away.

Lean would catch that in the source. An export can be written by anybody. Now we needed a file that would make the mistake disappear in PluPlu.

## A definition with no customers

Here is the first case from the test we kept, written in Lean notation. We have two unrelated types `A` and `B`, two objects `a` and `a2` of type `A`, and an object `b` of type `B`. For each `x` of type `A` we have a type `P x` and an object `p x` of that type. The fact that the result type can depend on the argument is one of the reasons a checker sometimes has to compute a value.

```lean
def warm1 : P a := p a
def test  : P a := p ((fun y : A => a) b)
```

The inner function promises to take an `A`, ignores it and returns `a`. If we had supplied `a2` the whole line would check. Instead we supplied `b`. Reduce the application too soon and the expression becomes `p a`, something we've already checked.

Now take out `warm1`. Nothing in `test` mentions it. The error is still there. On the experimental build, **now we catch it**.

| Preceding definitions | Experimental build | Arena build |
| --- | --- | --- |
| None | Reject | Reject |
| Only `warm1` | Accept | Reject |

The two files in the book differ by one definition record. They contain the same 51 expression rows. See for yourself.

```sh
diff guide/lab/cold.ndjson guide/lab/warm.ndjson
./pluplu -v -j 1 guide/lab/cold.ndjson
./pluplu -v -j 1 guide/lab/warm.ndjson
```

The edition you're running reports `application type mismatch` twice. The experimental revision, `300d6f8`, never went to the Arena as a submission.

## How to make an example smaller

Ordinarily I'd start by deleting every definition the disputed line doesn't use. Here that would have destroyed the example. We had to make two things smaller, the expression and the history of the checker that encountered it.

We tried 45 bad files with five earlier definitions present. The old build accepted 40. With the five definitions gone it still accepted four. For the first pair we put the definitions back one at a time. Only `warm1` by itself changed the verdict.

Opus’s [repair](https://github.com/firstpair/pluplu/commit/fd9ab824c56edc3653cc83d14065b7948fafc4b4) counts what evaluation leaves out. A remembered result carries a mark if the computation lost something. When that happens, knowing the value has the right type is insufficient. We still owe the original expression a check.

The [original generator](https://github.com/firstpair/pluplu/blob/fd9ab824c56edc3653cc83d14065b7948fafc4b4/tests/left_out.py) has 45 good companions, too. The suite grew by another pair before the Arena build. Run it with Lean beside us.

```sh
tc=leanprover/lean4:v4.38.0-rc1
prefix=$(elan run "$tc" lean --print-prefix)
python3 tests/left_out.py ./pluplu "$prefix/bin/leanchecker"
```

We got `92 cases, 0 wrong`. The next person who tries to save those twelve percent can have the test before starting work.
