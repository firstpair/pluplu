// Checking a whole export.
#pragma once
#include "base.h"

struct CheckOptions {
  int threads = 1;
  bool verbose = false;
  size_t stack_bytes = (size_t)1 << 30;   // per worker
  const char* only = nullptr;             // check only the declaration of this name
};

// The two kernels gave different answers (PLU_BOTH=1, a testing mode).
enum { EXIT_DISAGREE = 3 };

// Returns the exit code: EXIT_ACCEPT, EXIT_REJECT or EXIT_DECLINE.
int check_export(const CheckOptions& opt);
