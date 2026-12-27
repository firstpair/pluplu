# pluplu: a Lean 4 kernel in C++, built with FTLC.
# Use an existing local install or fetch the pinned release on first build.
# For an offline build with a different toolchain, set FTLC=/path/to/ftlc.
PINNED_FTLC := build/ftlc-$(shell uname -s)-$(shell uname -m)
FTLC ?= $(firstword $(wildcard .tools/ftlc/bin/ftlc) $(PINNED_FTLC))
SRC = src/main.cpp src/reader.cpp src/bignum.cpp src/base.cpp src/level.cpp src/ref_term.cpp \
      src/ref_tc.cpp src/ref_ind.cpp src/ref_decl.cpp src/implicit.cpp src/check.cpp src/ref_dbg.cpp \
      src/prelude.cpp src/sha256.cpp src/fast_eval.cpp src/fast_whnf.cpp src/fast_tc.cpp \
      src/fast_info.cpp src/order.cpp src/closed.cpp
HDR = $(wildcard src/*.h) src/pins.inc
CXXSTD = -std=c++23

all: pluplu

$(PINNED_FTLC): tools/fetch-ftlc.sh
	@mkdir -p build
	sh $< "$@"

pluplu: $(SRC) $(HDR) $(filter $(PINNED_FTLC),$(FTLC))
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
