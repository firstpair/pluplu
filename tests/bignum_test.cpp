// Self-check of the bignum code against Python-generated vectors.
#include "../src/bignum.h"
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>
int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "r");
  if (!f) return 2;
  Arena A;
  static char line[1 << 22];
  long n = 0, bad = 0;
  std::vector<std::string> tok;
  while (fgets(line, sizeof line, f)) {
    tok.clear();
    char* save = nullptr;
    for (char* t = strtok_r(line, " \n", &save); t; t = strtok_r(nullptr, " \n", &save)) tok.push_back(t);
    if (tok.size() < 4) continue;
    const std::string& op = tok[0];
    const BN* a = bn_from_decimal(A, (const u8*)tok[1].data(), tok[1].size());
    const BN* b = bn_from_decimal(A, (const u8*)tok[2].data(), tok[2].size());
    const BN* r = nullptr;
    if (op == "add") r = bn_add(A, a, b);
    else if (op == "sub") r = bn_sub(A, a, b);
    else if (op == "mul") r = bn_mul(A, a, b);
    else if (op == "div") r = bn_div(A, a, b);
    else if (op == "mod") r = bn_mod(A, a, b);
    else if (op == "gcd") r = bn_gcd(A, a, b);
    else if (op == "pow") r = bn_pow(A, a, bn_low(b));
    else if (op == "shl") r = bn_shl(A, a, bn_low(b));
    else if (op == "shr") r = bn_shr(A, a, bn_low(b));
    else if (op == "and") r = bn_and(A, a, b);
    else if (op == "or") r = bn_or(A, a, b);
    else if (op == "xor") r = bn_xor(A, a, b);
    else continue;
    char* got = bn_to_decimal(r);
    n++;
    if (tok[3] != got) {
      bad++;
      if (bad < 10) fprintf(stderr, "MISMATCH %s (%zu digits, %zu digits)\n", op.c_str(), tok[1].size(), tok[2].size());
    }
    free(got);
    if (A.total > (size_t)1 << 28) A.reset();
  }
  printf("%ld cases, %ld mismatches\n", n, bad);
  return bad || !n ? 1 : 0;
}
