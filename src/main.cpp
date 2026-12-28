// pluplu: checks a lean4export file. Exit 0 accept, 1 reject, 2 decline.
#include "check.h"
#include "prelude.h"
#include "ref.h"
#include "store.h"
#include <sys/resource.h>
#include <thread>

// What the processor calls itself, if it does.
static const char* processor() {
  alignas(u32) static char name[49];
#ifdef __x86_64__
  const auto ask = [](u32 leaf, u32* to) {
    asm volatile("cpuid" : "=a"(to[0]), "=b"(to[1]), "=c"(to[2]), "=d"(to[3]) : "a"(leaf), "c"(0));
  };
  u32 last[4];
  ask(0x80000000u, last);
  for (u32 i = 0; i < 3 && last[0] >= 0x80000004u; i++) ask(0x80000002u + i, (u32*)name + 4 * i);
#endif
  size_t n = strlen(name);
  while (n && name[n - 1] == ' ') name[--n] = 0;
  return name + strspn(name, " ");
}

// Where the time went, for files large enough that it matters. Results from a
// machine that one cannot log in to then tell what held the threads up.
static void tell_times(double begun, int threads) {
  const Times& T = g_times;
  if (T.bytes < LARGE_FILE) return;
  const double end = now_seconds();
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
  const char* const name = processor();
  fprintf(stderr, "pluplu: %.0f MB from %s, %d threads%s%s; ", (double)T.bytes * 1e-6, T.from_disk ? "the disk" : "memory", threads,
          *name ? " on " : "", name);
  if (T.from_disk) fprintf(stderr, "last chunk after %.3f s, ", T.last_chunk - begun);
  fprintf(stderr, "read after %.3f s, ", T.read - begun);
  if (T.from_disk) fprintf(stderr, "%llu of %u records checked by then, ", (unsigned long long)T.early, G.ntasks);
  fprintf(stderr, "all done after %.3f s; ", end - begun);
  if (T.from_disk) fprintf(stderr, "waited %.3f s for the disk and %.3f s for room, all threads together; ", T.disk, T.room);
  fprintf(stderr, "CPU %.2f s and %.2f s in the system, %ld page faults, %ld waits, %ld preemptions\n",
          (double)u.ru_utime.tv_sec + (double)u.ru_utime.tv_usec * 1e-6,
          (double)u.ru_stime.tv_sec + (double)u.ru_stime.tv_usec * 1e-6, u.ru_minflt + u.ru_majflt, u.ru_nvcsw, u.ru_nivcsw);
}

int main(int argc, char** argv) {
  const double begun = now_seconds();
  const char* path = nullptr;
  int threads = (int)std::thread::hardware_concurrency();
  bool verbose = false;
  bool read_only = false;
  bool digest = false;
  const char* only = nullptr;
  const char* print_pins = nullptr;
  const char* print_closure = nullptr;
  const char* show = nullptr;
  size_t stack_mb = 1024;
  for (int i = 1; i < argc; i++) {
    if (!strcmp(argv[i], "-j") && i + 1 < argc) threads = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-v")) verbose = true;
    else if (!strcmp(argv[i], "--read-only")) read_only = true;
    else if (!strcmp(argv[i], "--digest")) digest = true;
    else if (!strcmp(argv[i], "--only") && i + 1 < argc) only = argv[++i];
    else if (!strcmp(argv[i], "--stack-mb") && i + 1 < argc) stack_mb = (size_t)atol(argv[++i]);
    else if (!strcmp(argv[i], "--print-pins") && i + 1 < argc) print_pins = argv[++i];
    else if (!strcmp(argv[i], "--print-closure") && i + 1 < argc) print_closure = argv[++i];
    else if (!strcmp(argv[i], "--show") && i + 1 < argc) show = argv[++i];
    else if (argv[i][0] == '-') { fprintf(stderr, "usage: pluplu [-j N] [-v] FILE\n"); return EXIT_DECLINE; }
    else path = argv[i];
  }
  if (!path) { fprintf(stderr, "usage: pluplu [-j N] [-v] FILE\n"); return EXIT_DECLINE; }
  if (threads < 1) threads = 1;
  CheckOptions opt;
  opt.threads = threads;
  opt.verbose = verbose;
  opt.stack_bytes = stack_mb << 20;
  opt.only = only;
  const bool check = !show && !print_closure && !print_pins && !digest && !read_only;
  int rc = read_export(path, threads, verbose, check ? check_meanwhile(opt) : nullptr);
  if (rc) return rc;
  if (show) {
    // Debugging: a declaration's type, value and rules.
    u32 name = find_name_path(show);
    if (name == NONE || G.decl_of_name[name] == NONE) { fprintf(stderr, "no declaration %s\n", show); return EXIT_DECLINE; }
    const Decl* d = &G.decls[G.decl_of_name[name]];
    RK* K = new RK();
    K->init();
    K->begin_task(NONE, false);
    fprintf(stderr, "kind %u safety %u nlp %u n1..n4 %u %u %u %u flags %u task %u\n", (unsigned)d->kind, (unsigned)d->safety, d->nlp, d->n1, d->n2, d->n3, d->n4, (unsigned)d->flags, d->task);
    dbg_term(K->S, "type", K->S.import(d->type));
    if (d->value != NONE) dbg_term(K->S, "value", K->S.import(d->value));
    if (d->kind == DK_REC) {
      const u32* rules = d->ext + 1 + d->ext[0];
      for (u32 i = 0; i < rules[0]; i++) dbg_term(K->S, "rule", K->S.import(rules[3 + 3 * i]));
    }
    return 0;
  }
  if (print_closure) {
    prelude_print_closure(print_closure);
    return 0;
  }
  if (print_pins) {
    // Fingerprints of this export's built-in definitions, for src/pins.inc.
    prelude_print_pins(print_pins);
    return 0;
  }
  if (digest) {
    u64 d[2];
    store_digest(d);
    printf("%016llx %016llx\n", (unsigned long long)d[0], (unsigned long long)d[1]);
    return 0;
  }
  if (read_only) return 0;
  double t0 = now_seconds();
  rc = check_export(opt);
  if (verbose) fprintf(stderr, "check %.3fs: %s\n", now_seconds() - t0, rc == 0 ? "accepted" : rc == 1 ? "rejected" : "declined");
  tell_times(begun, threads);
  return rc;
}
