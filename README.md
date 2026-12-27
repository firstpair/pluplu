# PluPlu

**A fast C++ port of Lean** by [Alexy Khrabrov](https://chiefscientist.org/) · First Pair Press

[Book](https://firstpair.org/books/pluplu/) · [Read online](https://firstpair.org/read/pluplu/) · [Chapters](https://firstpair.org/read/pluplu/chapters/) · [PDF](https://firstpair.org/pluplu/pdf/) · [EPUB](https://firstpair.org/pluplu/epub/)

This is the book branch. It includes the checker as submitted at [79758f9](https://github.com/firstpair/pluplu/tree/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43). PluPlu rechecks Lean proof exports. It's experimental. Keep Lean's own check.

```sh
git clone -b guide https://github.com/firstpair/pluplu.git
cd pluplu
make
./pluplu -v -j 1 guide/lab/good.ndjson
./pluplu -v -j 1 guide/lab/bad.ndjson
```

The last command should reject the file and exit with 1. [The wrong ticket](guide/02-ticket.md) explains how to make these two files with Lean. The [evidence](guide/evidence/) includes the build and replay experiments. [FIRSTPAIR.md](FIRSTPAIR.md) explains how to build and publish the book.
