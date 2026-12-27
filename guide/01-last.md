# The last kernel

PluPlu was the last of the four Lean kernels we built. It proved the fastest.

On December 27, 2026, our [first PluPlu entry](https://github.com/leanprover/lean-kernel-arena/actions/runs/52081737079/job/161040555017) checked Mathlib in **7.46 seconds**. The next fastest on the board, AITP, written in Rust, had taken 8.50. Both used eight threads. Both got all 502 scored tests right.

That was revision `e61f5d0`. The one you'll build here came next. It did the same job with 27 percent fewer instructions, took 8.30 seconds and still finished first by elapsed time. How did we do less work and keep you waiting longer?

I had spent the day before figuring out how to catch AITP with Orleans. I still wanted to catch it with Orleans. But by then we had gone back to C++.

Look at the Danish flag on the cover. It's for Bjarne Stroustrup. Of the four languages we chose, his was the oldest. We gave it FTLC, a new compiler that turns all nineteen of our C++ files into a working program in a fifth of a second. With the oldest language and the newest compiler we broke our own record for checking Mathlib.

## What did we race?

Suppose you and I agree on the rules of chess. You send me the moves of a game. It may have taken you a lifetime to learn to play that well. I can tell whether your knight moved legally without knowing why you moved it.

Lean does something extraordinary for mathematics. You can ask it to help you *find* a proof. Then you can hand the proof to somebody else, who can *check* it without having to be as clever as you were when you found it.

The part that checks is called the **kernel**. Mathlib is a library of mathematics written in Lean. For this race Lean had already done the work of turning the mathematicians' instructions into explicit proofs. The [Lean Kernel Arena](https://arena.lean-lang.org/) gave the checkers the same file, about 6.7 billion bytes long. They had to read it, sort out what depended on what, and check the declarations in it.

That's the part of Lean we ported. You can't sit down at PluPlu and ask it to help you prove a theorem. You can ask it a question I find increasingly interesting as AI writes more of our code. *Did the program that says it proved this give me a proof I can check for myself?*

![The Danish flag over Copenhagen harbor, in honor of Bjarne Stroustrup.](guide/art/pluplu-headboard.png)

## Four ways to try

We built LeanOx in OxCaml, BLean in Blood and Orleans in Rattle. Blood and Rattle are languages designed with AI programmers in mind. With PluPlu we went back to the language of Lean's own kernel and wrote a checker of our own. It was our first in C++ and the first independent C++ entry in the Lean 4.38 round. There had been two in the [previous round](https://arena.lean-lang.org/round/2026-12/).

Why do it four times? In one project an idea can look inevitable. In the next, somebody does without it. By the fourth you can ask which of your difficulties came from the mathematics and which came from a decision you made about how to represent it in memory.

The AI agents working with me on PluPlu, Opus and Astra, could try those decisions on separate branches. A change that looked good in one branch had to survive the other one's tests. The most instructive change in this book saved work, passed a test run and was withdrawn three minutes after the good news. We'll reproduce what was wrong with it.

First we'll do a small piece of mathematics. You can follow it on paper. If you have a terminal, the distance from the proof to a convincing impostor is one keystroke.
