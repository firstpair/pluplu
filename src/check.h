// Checking a whole export.
#pragma once
#include "base.h"
#include <vector>

struct CheckOptions {
  int threads = 1;
  bool verbose = false;
  size_t stack_bytes = (size_t)1 << 30;   // per worker
  const char* only = nullptr;             // check only the declaration of this name
};

// The two kernels gave different answers (PLU_BOTH=1, a testing mode).
enum { EXIT_DISAGREE = 3 };

// To be asked for before the export is read: what can be checked meanwhile
// (store.h). Null if nothing.
struct Meanwhile;
const Meanwhile* check_meanwhile(const CheckOptions& opt);

// Returns the exit code: EXIT_ACCEPT, EXIT_REJECT or EXIT_DECLINE.
int check_export(const CheckOptions& opt);

// After that: the large arrays of the kernels that did it.
void kernel_stores(std::vector<Range>& all);
