# pluplu: a Lean 4 kernel in C++, built with FTLC.
FTLC ?= .tools/ftlc/bin/ftlc
SRC = src/main.cpp src/reader.cpp src/bignum.cpp src/base.cpp src/level.cpp src/ref_term.cpp \
      src/ref_tc.cpp src/ref_ind.cpp src/ref_decl.cpp src/check.cpp src/ref_dbg.cpp \
      src/prelude.cpp src/sha256.cpp src/fast_eval.cpp src/fast_whnf.cpp src/fast_tc.cpp \
      src/order.cpp
HDR = $(wildcard src/*.h) src/pins.inc
CXXSTD = -std=c++23

all: pluplu

pluplu: $(SRC) $(HDR)
	$(FTLC) $(CXXSTD) -O3 $(SRC) -o $@

# The same sources with clang, for differential runs and sanitizers.
build/pluplu-clang: $(SRC) $(HDR)
	@mkdir -p build
	clang++ $(CXXSTD) -O3 -Wall -Wextra -Wno-unused-parameter $(SRC) -o $@

build/pluplu-asan: $(SRC) $(HDR)
	@mkdir -p build
	clang++ $(CXXSTD) -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -DPLU_DEBUG $(SRC) -o $@

clean:
	rm -f pluplu build/pluplu-clang build/pluplu-asan

.PHONY: all clean
