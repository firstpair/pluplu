# Fifty-eight milliseconds

I was still rooting for Orleans.

At 08:48 UTC on December 27 the Arena had our C++ checker ahead of AITP by more than a second. By 18:50 the fastest two by elapsed time were both ours. The Arena had carried forward AITP’s time from December 23. Orleans had overtaken AITP and come within **58 milliseconds** of PluPlu.

Here are the [later results](https://github.com/leanprover/lean-kernel-arena/actions/runs/52151763506) for our four kernels and the Rust checker we had been chasing. Each used eight threads. Of 38 entries, 32 finished Mathlib with an acceptance.

| Checker | Language | Elapsed | Billion instructions |
| --- | --- | ---: | ---: |
| PluPlu | C++ | 8.296 s | 197.3 |
| Orleans | Rattle | 8.354 s | 165.1 |
| AITP | Rust | 8.505 s | 237.6 |
| BLean | Blood | 11.063 s | 467.8 |
| LeanOx | OxCaml | 21.634 s | 1,050.7 |

The first thing I would ask on seeing that table is what happened to our 7.46 seconds.

## We saved 74 billion instructions

We changed PluPlu. The [earlier revision](https://github.com/leanprover/lean-kernel-arena/actions/runs/52081737079/job/161040555017) used 271.7 billion instructions. The [later revision](https://github.com/leanprover/lean-kernel-arena/actions/runs/52136716990/job/161216619052) used 197.3 billion. Processor time summed across the threads came down from 51.66 to 45.05 seconds. The time I waited went *up*.

![The two PluPlu runs. Elapsed seconds rose while instructions and total processor time fell.](guide/art/clocks.png)

Suppose eight people can each do their part of a job in five minutes. How long will I have to wait?

If they can all start immediately, five minutes. If one person spends two minutes handing things out before the others can begin, I’ll be there longer.

A file gives you another way to get stuck. Let seven workers finish while the eighth has just picked up a single enormous proof. You can't cut that proof in half merely by hiring another worker.

So PluPlu [starts large records early](https://github.com/firstpair/pluplu/commit/b63e0b96630d234e10b30e8e6272eee59be58315), estimating size by the number of rows. A worker that runs out can take half of a colleague's remaining batch. One worker keeps moving forward in file order. If an early definition is bad, a later computation that relies on it could keep a worker busy indefinitely. Somebody ought to get to the bad definition.

There's a further obligation. Suppose A cites B and B cites A. You can't justify either by telling two workers to assume the other one is finished. PluPlu first looks for evidence in the file order that dependencies run backwards. When that doesn't settle it, the checker can search for a circle. Related inductive types that Lean introduces together count as a unit.

Those are reasons to study the schedule. Two job timings cannot tell us who waited for whom. The Arena records one observation per checker on this file and can carry forward earlier results. Nobody should promise to win a rerun by fifty-eight milliseconds.

## Why the board said eighth

PluPlu accepted all 268 valid tests and rejected all 234 invalid ones. Twelve other files had no required answer. The Arena counts wrong answers first. For its Mathlib comparison it converts instructions into seconds at six billion instructions per second. Our later 197.3 billion give about 32.9 of those seconds.

PluPlu was **eighth on that board and first by elapsed time on Mathlib**. Orleans spent fewer instructions. Both are facts I'd like a programmer deciding what to try next to have in front of her.
