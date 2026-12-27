# Twenty-four bytes

Look again at line 14 of the little export. The reader learns that expression number 7 is a bound variable. Where should it put that fact?

PluPlu puts it in slot 7.

The big Mathlib export had 118,667,316 lines. Plenty of them describe things other than expressions. But for the ones that do, the exporter has already done us a considerable favor. It has assigned numbers densely. We can use the number itself to find the row, over and over again, for the rest of the check.

## A piece of C++ you can weigh

Here are the data fields of [an expression row](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/store.h). Each `u32` is a 32-bit unsigned integer.

```cpp
struct Row {
  u32 w, a, b, c;
  u32 hi;
  u32 rep;
};
static_assert(sizeof(Row) == 24, "rows are packed");
```

The first word tells us what kind of expression this is and carries some facts about it. For a bound variable, `a` contains the index. For a function applied to an argument, `a` and `b` tell us where to find the function and the argument. One small piece of storage can serve a dozen purposes because we know which kind of expression we're looking at.

Suppose we padded every row to 32 bytes to make the arithmetic easy. For every million rows we would pay another eight million bytes. So we kept the six words and looked at the arithmetic.

![Row 7 begins 168 bytes from the start. Its six four-byte fields fill the space up to row 8.](guide/art/row.png)

The obvious address calculation is `base + 24 × i`. For slot 7, that's 168 bytes past the start. In the machine code FTLC produced for x86-64, finding a row involved a multiply by 24. What if the next row you want depends on a number you can only get by reading this one? You wait for the multiply before you even know where to look next.

Our version of the indexing operator forms `i + 2 × i`. The processor can do that in one address calculation. The load can scale the result by eight as part of finding its operand. Seven becomes twenty-one and the load still goes to byte 168.

This is an absurdly specific thing to teach a compiler from the outside. I like it. It shows exactly how far down we could go without changing the language of the program.

The [change](https://github.com/firstpair/pluplu/commit/bd11cc5d24ab058c7151059bb594bf7163d3b0a5) also changed how we compared several words at once and held a lookup key while computing a value. In alternating eight-thread runs on our Xeon, median Mathlib time went from 8.89 to 8.65 seconds. That's the result for the group of changes. To put a price on the multiplication alone we'd have to put just that multiplication back.

## Reading in parallel

The [reader](https://github.com/firstpair/pluplu/blob/79758f94e65c5fb9f34d06fe1a802c07ffd9bb43/src/reader.cpp) cuts the file at line boundaries. Different threads can put rows straight into their final positions. On machines with AVX2 it recognizes common layouts and can pick several numbers out of a line together. If the keys come in an unfamiliar order it has a general JSON parser to fall back on.

Now let somebody give two different threads a row numbered 7. Even though we mean to turn down the file, the two threads might write to the same location before we discover the error. A promise to reject it later does nothing for a C++ data race today.

PluPlu uses atomic stores for the competing writes and checks how the pieces fit. In the version we are reading, checking the declarations waits until the reader has finished. Once the order checks have settled the last details, the workers can share the store without taking turns to read it.

That last paragraph is as much a part of the case for learning C++ as the multiplication is. You get to decide exactly where the bytes go. You owe an account of who can be writing them.
