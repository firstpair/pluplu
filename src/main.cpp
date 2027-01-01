// pluplu: checks a lean4export file. Exit 0 accept, 1 reject, 2 decline.
#include "check.h"
#include "meter.h"
#include "prelude.h"
#include "ref.h"
#include "store.h"
#include <sys/resource.h>
#include <thread>

#ifdef __x86_64__
static void cpuid(u32 leaf, u32 part, u32* to) {
  asm volatile("cpuid" : "=a"(to[0]), "=b"(to[1]), "=c"(to[2]), "=d"(to[3]) : "a"(leaf), "c"(part));
}
#endif

// What the processor calls itself, if it does.
static const char* processor() {
  alignas(u32) static char name[49];
#ifdef __x86_64__
  u32 last[4];
  cpuid(0x80000000u, 0, last);
  for (u32 i = 0; i < 3 && last[0] >= 0x80000004u; i++) cpuid(0x80000002u + i, 0, (u32*)name + 4 * i);
#endif
  size_t n = strlen(name);
  while (n && name[n - 1] == ' ') name[--n] = 0;
  return name + strspn(name, " ");
}

// Its caches, and how many threads share each: two at the first level are two on
// a core.
static void tell_caches() {
#ifdef __x86_64__
  u32 r[4];
  cpuid(0, 0, r);
  const bool amd = r[1] == 0x68747541u;   // "Auth"
  const u32 last = r[0];
  cpuid(0x80000000u, 0, r);
  if (amd ? r[0] < 0x8000001Du : last < 4) return;
  for (u32 i = 0; i < 8; i++) {
    cpuid(amd ? 0x8000001Du : 4, i, r);
    const u32 kind = r[0] & 31;
    if (!kind) return;
    if (kind == 2) continue;   // for instructions only
    const u64 bytes = ((r[1] >> 22) + 1ull) * ((r[1] >> 12 & 1023) + 1) * ((r[1] & 4095) + 1) * (r[2] + 1ull);
    fprintf(stderr, ", L%u %llu KB for %u", r[0] >> 5 & 7, (unsigned long long)bytes >> 10, (r[0] >> 14 & 4095) + 1);
  }
#endif
}
// Which processors are on one core, by the first: 0,1 or 0,4 of eight.
static void tell_neighbours() {
  char text[256];
  if (!small_file("/sys/devices/system/cpu/cpu0/topology/thread_siblings_list", text, sizeof text)) return;
  text[strcspn(text, "\n")] = 0;
  fprintf(stderr, ", on one core %s", text);
}

// Where the time went, for files large enough that it matters. Results from a
// machine that one cannot log in to then tell what held the threads up.
static void tell_times(double begun, int threads) {
  const Times& T = g_times;
  if (T.bytes < LARGE_FILE) return;
  const double end = now_seconds();
  const MemoryCounts now = memory_counts();
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
  const char* const name = processor();
  fprintf(stderr, "pluplu: %.0f MB from %s, %d threads%s%s", (double)T.bytes * 1e-6, T.from_disk ? "the disk" : "memory", threads,
          *name ? " on " : "", name);
  tell_caches();
  tell_neighbours();
  fprintf(stderr, "; ");
  if (T.from_disk) fprintf(stderr, "last chunk after %.3f s, ", T.last_chunk - begun);
  fprintf(stderr, "read after %.3f s, ", T.read - begun);
  if (T.from_disk) fprintf(stderr, "%llu of %u records checked by then, ", (unsigned long long)T.early, G.ntasks);
  if (T.went_on != 0) fprintf(stderr, "checking went on after %.3f s, ", T.went_on - begun);
  fprintf(stderr, "all done after %.3f s; ", end - begun);
  if (T.from_disk) fprintf(stderr, "waited %.3f s for the disk and %.3f s for room and parsed for %.3f s, all threads together; ", T.disk, T.room, T.parse);
  fprintf(stderr, "CPU %.2f s and %.2f s in the system, %ld page faults, %ld waits, %ld preemptions",
          (double)u.ru_utime.tv_sec + (double)u.ru_utime.tv_usec * 1e-6,
          (double)u.ru_stime.tv_sec + (double)u.ru_stime.tv_usec * 1e-6, u.ru_minflt + u.ru_majflt, u.ru_nvcsw, u.ru_nivcsw);
  // How memory was, and what it took to get more.
  const bool counted = T.free_at_first != 0;   // other systems do not say
  if (counted) fprintf(stderr, "; at first %.0f MB of memory were free and %ld large pages ready", (double)T.free_at_first * 1e-6, T.ready_at_first);
  if (T.looks) fprintf(stderr, ", and %u of %u places in the file in memory", T.there, T.looks);
  if (counted) fprintf(stderr, "; %.0f of %.0f MB of rows on large pages (%s), none wanted from %u times on, %ld ready at the end",
                     (double)T.rows_large * 1e-6, (double)T.rows * 1e-6, T.large_where, g_large_pages_off, large_pages_ready());
  fprintf(stderr, "; made %.0f MB of memory ready in %.2f s, all threads together", (double)g_made_bytes.load() * 1e-6, (double)g_made_ns.load() * 1e-9);
  const auto tell = [=](const char* when, const MemoryCounts& a, const MemoryCounts& b) {
    fprintf(stderr, "; %s: CPU %.2f s and %.2f s in the system", when, b.user - a.user, b.system - a.system);
    if (counted) fprintf(stderr, ", %llu large pages given and %llu refused after %llu searches, %llu reclaims",
                       (unsigned long long)(b.given - a.given), (unsigned long long)(b.refused - a.refused),
                       (unsigned long long)(b.searches - a.searches), (unsigned long long)(b.reclaims - a.reclaims));
  };
  tell("reading", T.at_first, T.when_read);
  tell("afterwards", T.when_read, now);
  // A lone read within 2 MB, and among all rows, which are on many more pages. And
  // among as many rows on large pages as on small ones.
  const u64 lines = (u64)G.nnodes * sizeof(Row) / 64, some = 1u << 15;
  const u64 both = (T.on_large.bytes < T.on_small.bytes ? T.on_large.bytes : T.on_small.bytes) / 64;
  if (T.bytes >= HUGE_FILE && lines > 2 * some && !(lines >> 32)) {
    const char* const rows = (const char*)G.nodes.p;
    fprintf(stderr, "; a lone read takes %.0f and %.0f ns, clock %.2f GHz", lone_read(rows + lines / 2 / some * some * 64, some),
            lone_read(rows, lines), clock_rate());
    if (both > some)
      fprintf(stderr, "; %.0f ns within %.0f MB on large pages, %.0f ns on small ones", lone_read(rows + T.on_large.at, both),
              (double)both * 64e-6, lone_read(rows + T.on_small.at, both));
    if (T.lone != 0) fprintf(stderr, "; %.0f ns and %.2f GHz while all threads were at work", T.lone, T.clock);
  }
  meter::tell();
  fprintf(stderr, "\n");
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
  // When a process ends, one thread gives its memory back, page by page. If there
  // are many, all of them do it first.
#ifdef PLU_DEBUG
  const long MANY = 1;
#else
  const long MANY = 1 << 14;
#endif
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
  if (u.ru_minflt >= MANY) {
    std::vector<Range> all = {{G.nodes.p, (size_t)G.nnodes * sizeof(Row)},
                              {G.name_index, ((size_t)G.name_index_mask + 1) * 8},
                              {G.names, (size_t)G.nnames * sizeof(NameEnt)},
                              {G.decls, (size_t)G.ndecls * sizeof(Decl)},
                              {G.tasks, (size_t)G.ntasks * sizeof(Task)},
                              {G.decl_of_name, (size_t)G.nnames * 4},
                              {G.crefs, (size_t)G.ncrefs * 8},
                              {G.lets, (size_t)G.nlets * 8},
                              pool_range()};
    kernel_stores(all);
    const double t1 = now_seconds();
    give_back_pages(all.data(), all.size(), threads);
    if (g_times.bytes >= HUGE_FILE) fprintf(stderr, "pluplu: gave its memory back in %.3f s\n", now_seconds() - t1);
  }
  return rc;
}
