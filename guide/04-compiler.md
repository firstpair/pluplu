# A fifth of a second

In the early days of C++ you could tell quite a lot about a programmer's habits by finding out how long the build took. If it took twenty minutes, there was time for a walk. If you needed just one more print statement when you got back, you had a reason to regret leaving it out.

What does an AI programmer do during the walk?

## Build the whole thing

We gave [FTLC](https://rysana.com/ftlc) all nineteen C++ files in PluPlu, in a single command. The initials stand for **Faster Than Light Compiler**. Rysana makes it for C23 and C++23. It has its own library and runtime. It can work on several cores, share the work of processing headers across source files and emit a finished executable directly. There is no separate trip through an assembler and linker in this build.

Look at the last line of the main rule in our [Makefile](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/Makefile).

```makefile
$(FTLC) $(CXXSTD) -O3 $(SRC) -o $@
```

`CXXSTD` selects C++23. `SRC` expands to those nineteen filenames. The target, `$@`, is `pluplu`. We asked for optimization. If we timed a quick debug build and then raced a different executable, we would still have to wait for the one we wanted to measure.

For this book we timed something I hadn't timed for the Arena. How soon after asking for a fresh build can I have evidence that the new checker knows one ticket from the other?

```sh
python3 guide/evidence/build.py
```

The script takes the checker from Git at `79758f9` and builds in a temporary directory. Before every build it removes the executable. It starts the clock just before invoking Make, takes a reading when Make returns, then starts PluPlu twice. Once on each ticket. It checks both exit codes.

| What we waited for | Median elapsed |
| --- | ---: |
| Complete optimized build | 0.202 s |
| Same build and both checks | 0.377 s |

Those readings share a starting line. On an M1 Max we did one warmup and eleven measured trials.

We had the compiler and both exports on disk. Each executable was 795,008 bytes. The [individual readings](https://github.com/firstpair/pluplu/blob/guide/guide/evidence/build.csv) include the warmup.

## What I would spend the time on

Suppose an agent tells you that a certain cache saves a great deal of work. Ask it to compile a version without the cache. Better yet, ask for a version that looks up the answer, sets it aside, recomputes the answer the long way and stops on the first difference.

You might keep that program for an hour. It could be much too slow to ship. It only has to live long enough to give you a file on which the two answers differ.

I think this is an underappreciated property of a programming language in the AI era. How cheaply can you build the program that will tell you what's wrong with the program you intend to keep?

Two tickets are a smoke test. The rest of this book is about choosing harder questions.
