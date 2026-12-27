# Who gets to say yes?

We put two kernels inside PluPlu. An easy way to misunderstand what we did is to imagine a vote.

Try the two tickets again. The variable `PLU_BOTH` turns on a diagnostic mode.

```sh
PLU_BOTH=1 ./pluplu -v -j 1 good.ndjson
PLU_BOTH=1 ./pluplu -v -j 1 bad.ndjson
```

Look for `1 by both` on the first file and `1 rejected` on the second. Both runs report `0 disagreements`. In normal operation only one kernel needs to look at the first proof.

## A table and a pencil

Imagine a function that adds three to its argument. To work out its value at five, you can copy its body onto a piece of paper, replacing the argument with five. Or you can leave the body alone and keep a little table saying that, for this call, the argument is five.

The **reference kernel** works with terms and makes substitutions. The **fast kernel** keeps the original rows and supplies values for their variables. It can remember a function together with the values it needs when somebody eventually calls it. Programmers call this combination a closure.

What should go in the table? Return to the body of `second`. We opened four binders to get there. To find the value of `hq` we need one entry. To establish that its type is the one we promised, we also need to know what `Q` means. Those are different questions asked of different rows.

The reader marks which surrounding variables each expression uses. The fast kernel can reuse work on a row when the relevant values match, even if other entries in the table have changed. A lot of the ingenuity in PluPlu went into making those little tables smaller. There is a particularly good saving when an argument's value won't be needed in any later type. We can check the argument without computing its value.

## The handoff

For an ordinary eligible declaration the [dispatcher](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/check.cpp) gives the fast kernel first refusal. If it can establish that the declaration checks, we're done with it. If it runs out of ideas, the reference kernel takes over.

A fast kernel that gives up too often makes you wait. A fast kernel that says yes once too often can let a bad proof through without the reference kernel ever seeing it.

Some work goes directly to the reference kernel. It handles whole families of related types introduced together, with help on typing from the fast kernel where available. The file reader and the dependency checks also have grounds of their own for turning down a file.

Try the reference kernel by itself.

```sh
PLU_FAST=0 ./pluplu -j 1 bad.ndjson
echo "$?"
```

It returns 1. A handoff followed by a rejection is quite ordinary. In comparison mode a fast acceptance contradicted by the reference kernel is a disagreement. That mode has a special exit code for it, **3**.

Both paths read the same store and rely on some of the same machinery. They can agree and both be wrong. This is why we also ran Lean's checker on the two tickets. In a moment we'll have a much better use for a third opinion.
