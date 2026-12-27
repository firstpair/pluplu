# The wrong ticket

You have a train ticket to Copenhagen and a ticket to a concert there. At the door of the concert hall you hand the usher your train ticket.

Both tickets are genuine. You have every right to be at the concert. What should the usher say?

## An entire theorem

Here is the little piece of Lean we'll use. You can read `Prop` as “something that can be true or false.” Think of `P` as the claim that you may ride the train and `Q` as the claim that you may go to the concert.

```lean
prelude
theorem second (P Q : Prop) (_hp : P) (hq : Q) : Q := hq
```

You give me two claims, evidence for the first and evidence for the second. I promise you evidence for the second. My proof consists of handing you `hq`. The underscore on `_hp` lets Lean know I meant to leave that ticket in my pocket.

Why bother to prove something so obvious? Because if you give me both tickets I can make **either** claim stick. You won't catch me handing back the wrong ticket by finding out whether the claim is true.

## Put it on your machine

Use an interactive shell with Git, Make, curl, a SHA-256 utility and [Elan](https://github.com/leanprover/elan), Lean's toolchain manager. Python 3 will be useful later. Start in a fresh directory. Leave “exit on error” off. We want to see rejections.

```sh
git clone -b guide https://github.com/firstpair/pluplu.git
cd pluplu
make
```

The `guide` branch carries the examples alongside the checker from [Arena submission 79758f9](https://github.com/firstpair/pluplu/tree/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43). Stay in this directory. The first build fetches FTLC 0.4.24 and checks its digest with `sha256sum` or `shasum`. The script has binaries for Linux on x86-64 and Arm64, and for Apple silicon. We ran the examples on an M1 Max. This FTLC release calls its Arm builds experimental. On an Intel Mac with recent Clang, try `make build/pluplu-clang` and use `./build/pluplu-clang` for the ticket experiment. The build measurements require FTLC.

```sh
tc=leanprover/lean4:v4.38.0-rc1
elan toolchain install "$tc"
cp guide/lab/Pair.lean .
elan run "$tc" lean -o Pair.olean Pair.lean
LEAN_PATH=. elan run "$tc" leanexport Pair > good.ndjson
```

The word `prelude` kept Lean from importing the usual library. Lean wrote the compiled module `Pair.olean`. We told the exporter to look in the current directory for the module called `Pair`. Out came nineteen lines of JSON, one record per line.

```sh
./pluplu -j 1 good.ndjson
echo "PluPlu returned $?"
elan run "$tc" leanchecker --from-export good.ndjson
```

PluPlu says nothing. The shell prints `PluPlu returned 0`. Lean's own checker says `Lean default kernel accepts the solution`. We now have two programs that agree about an easy question.

If you would like to try PluPlu before installing Lean, the two exports are in `guide/lab`. Copy them to the current directory and run just the PluPlu commands. When you make the export yourself, you also get to check where those nineteen lines came from.
