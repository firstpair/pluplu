# Why C++ still wins

Here's my favorite line of C++ in PluPlu.

```cpp
static_assert(sizeof(Row) == 24, "rows are packed");
```

It tells the next programmer something we paid to find out. It tells the compiler to stop if we lose it. The next programmer might be an AI agent about to improve the representation of a proof.

That agent doesn't need to remember a conversation with me. It can discover the constraint a fifth of a second into its first build. If it has a good reason to spend another eight bytes, we'll have something quite specific to talk about.

## Give an agent a way to be wrong

We made two bets. With Blood and Rattle we asked what a language would look like if you knew from the start that AI agents would be writing it. With C++ we asked what you could do with all the control the language already gave us if trying something cost almost nothing.

I can give one agent the job of making the rows smaller and another the job of finding two expressions that the smaller representation confuses. An agent can examine what FTLC did with an address calculation, change the C++, and measure the result on the real library. It can put the multiplication back. It can run the same expression twice, first in an empty room and then with exactly one earlier definition for company.

This is why I call C++ a winner in the AI era. We could work on the mathematics of substitution in the morning and on the way a processor finds the seventh row in the afternoon. We could express both decisions in the same program, build the whole thing while the conversation was still about that line, and put the result up against everybody else's.

There's one experiment our four entries don't give us. We didn't translate one identical implementation into four languages and hold everything else fixed. PluPlu won a race with other programs. A language wins my business when it lets us find out *why*.

## What I would put in the editor

Keep Lean's check. Put PluPlu beside it. If they disagree, save the input before you start improving it.

We have already found two exports that Lean accepts and the version in this book can reject. They use `Nat.rec`, the rule for computing by cases and recursion on natural numbers, without listing that generated rule explicitly. We [reported the limitation](https://github.com/leanprover/lean-kernel-arena/pull/615). Astra’s [later change](https://github.com/firstpair/pluplu/commit/c6bd21c3bff74b7da0965ff444ae15f2ab32110b) reconstructs missing rules for ordinary single-type blocks.

An acceptance is also relative to what you gave the checker. If the file introduces a claim as an axiom, a subsequent theorem may use it. You still have to decide whether you meant to grant it. Nobody has proved that PluPlu implements Lean correctly.

Here is the record I want when I open a change in Rox, our VS Code setup. Show me the statement we meant to prove, who wrote it and what it assumes. Give me the exact source, toolchain, dependencies, export and command. Show me the good ticket and the bad ticket. When any of those ingredients changes, have Rat arrange another check and let the Den keep the evidence, including what we haven't covered yet.

That's the direction I mean by [Continuous Proving](https://firstpair.org/books/continuous-proving/). The green checkmark is ultimately human. I want the machine to bring me back to the place in the code where my judgment matters.

At the door of the concert hall I don't want an usher who has established beyond a doubt that somebody, somewhere, has a ticket. I want the usher to look at the one in my hand.
