# Change one digit

Count backwards from the end of the theorem. Which name did we introduce last? `hq`. We'll give it number zero. One step farther back is `_hp`.

![The four binders, numbered from the inside out. Zero selects the concert ticket. One selects the train ticket.](guide/art/tickets.png)

This way of referring to a bound variable by its distance from the place that introduced it is called a **de Bruijn index**. It has a pleasant consequence. A mathematician in Copenhagen can give all four names Danish spellings and the numbers still work.

## The edit

```sh
sed 's/"bvar":0/"bvar":1/' good.ndjson > bad.ndjson
diff good.ndjson bad.ndjson
```

Read the diff. On this particular export there is exactly one such zero.

```text
14c14
< {"bvar":0,"ie":7}
---
> {"bvar":1,"ie":7}
```

The number 7 identifies the expression. The number after `bvar` tells us which variable the expression means. The declaration on the last line of the file still points at the same statement and the same proof body. We changed something the body refers to.

```sh
./pluplu -v -j 1 bad.ndjson
echo "PluPlu returned $?"
elan run "$tc" leanchecker --from-export bad.ndjson
```

Look for these two lines among PluPlu's diagnostics and the shell's reply.

```text
rejected: second: the value's type does not match the declared type
PluPlu returned 1
```

Lean shows us the type it found and the one we promised. Here is the telling part of its answer.

```text
  ∀ (P Q : Prop), P → Q → P
but it is expected to have type
  ∀ (P Q : Prop), P → Q → Q
```

Read the arrows as “give me a proof of P, then one of Q, and I'll give you a proof of …” Only the last letter differs. We have supplied a perfectly good proof of a different theorem.

## A zero you can't spend

```sh
./pluplu --read-only bad.ndjson
echo "Read only returned $?"
```

The answer is 0. We didn't fix anything. We asked the reader to load the file and stop. The file is perfectly readable.

On a full check, **0** means acceptance, **1** rejection and **2** that PluPlu declined to decide. Give it the name of a missing file and you can get 2. If you record just the digit, nobody looking at your results tomorrow will know whether you checked the proof or only read the file.

Keep the command. We'll come back to that when we put the checker to work.
