# On your workbench

The [book branch](https://github.com/firstpair/pluplu/tree/guide) keeps the source code and the experiments together. The commit on the information page identifies the book. The checker in this edition is the one that [PR 615](https://github.com/leanprover/lean-kernel-arena/pull/615) took to the Arena, `79758f9`. Use the named branch in the first command in “The wrong ticket.” The repository's default branch has a different checker.

## One command for the examples

In the same checkout, with the Lean toolchain from the second chapter installed, run

```sh
python3 guide/check.py
```

It regenerates the ticket, checks the one-byte edit, tests the different ways of asking PluPlu for a verdict and checks the two histories against Lean. It also verifies the arithmetic in the book against the small [tables of measurements](https://github.com/firstpair/pluplu/tree/guide/guide/evidence). You can run it without downloading Mathlib.

To try a larger example, export Lean's own initial library. Allow a few hundred megabytes for the file. Choose a new filename if you already have an `Init.ndjson` you want to keep.

```sh
tc=leanprover/lean4:v4.38.0-rc1
elan run "$tc" leanexport Init > Init.ndjson
./pluplu -v -j 8 Init.ndjson
PLU_BOTH=1 ./pluplu -v -j 8 Init.ndjson
```

Read the line beginning `read` to see how the input divides into expressions and declarations. Our export held 6,958,570 expressions and 69,956 declarations. In the ordinary run, the fast kernel accepted 67,871 records on its own. In the comparison run, we saw zero disagreements. If you change the checker, try one worker as well as eight. Whenever you record a time, say which mode you timed.

## Recover a mistake

With the pinned compiler from the Makefile, you can repeat the experiment with the old checker, too. From a full clone, run

```sh
python3 guide/evidence/history.py
```

The script builds the experimental revision, the repair and the Arena revision in a temporary directory. It uses the same generator for all three. A successful replay here means that the old checker gives the wrong answers we recorded for it. You should see `Reproduced 190 verdicts for each of three builds.`

Where did 190 come from? Forty-five pairs make ninety files. Keep the five earlier definitions in each file, then leave them out, and you have 180. For the first pair, put the definitions back one at a time. That's another five runs for each of the two inputs in that pair.

Open [the results](https://github.com/firstpair/pluplu/blob/guide/guide/evidence/history.csv). Find the rows called `01-bad-none.ndjson` and `01-bad-only1.ndjson`. Cover the last two columns with your hand. If you saw only the first row, what would you tell the person who had just changed the evaluator?

## Follow a row through the code

Begin with [the reader and the store](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/store.h). Look for `T_BVAR` and `Row`. Then read the opening comments in [the fast kernel](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/fast.h) and [the reference kernel](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/ref.h). Compare the two ways of supplying the argument to a function. For the question about the length of a list, start in [the prelude](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/prelude.h).

For a different answer to the same design problem, open [The LeanOx Guide](https://firstpair.org/books/leanox/). For the compiler we used here, see [FTLC 0.4.24](https://github.com/rysana-os/ftlc/releases/tag/0.4.24). For the race, compare [the first submission](https://github.com/leanprover/lean-kernel-arena/pull/612) with the [later board](https://github.com/leanprover/lean-kernel-arena/tree/0f1680bcad10a23170495b412e58374c0470fdc4). The [live Arena](https://arena.lean-lang.org/) will have moved on by the time you read this.

Opus reviewed this book against the source and repeated the ticket and regression experiments with Clang. Astra ran them with FTLC. The measurements of build time are for FTLC.

*Alexy Khrabrov · December 27, 2026*
