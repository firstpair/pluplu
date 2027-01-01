#include "meter.h"
#include <sched.h>
#include <time.h>
#include <unistd.h>
#if defined(__linux__) && defined(__x86_64__)
#define METER_EVENTS 1
#include <sys/syscall.h>
#ifndef SYS_perf_event_open
#define SYS_perf_event_open 298   // on this processor
#endif
#endif

namespace meter {
namespace {

struct Event { u16 code; u8 mask; };
const u32 MOST = 4;         // counters of a thread

struct Share {              // what one thread did in one phase
  double cpu[2] = {};       // seconds, by the kind of work
  u64 count[2][MOST] = {};
  Event event[MOST] = {};   // what was counted
  u32 counters = 0;
  bool shared = false;      // not all the time: then the numbers are estimates
  double away = 0, in_line = 0;   // seconds not on a processor, and of these in line for one
};
Share g_shares[2][THREADS];
Checked g_checked[THREADS];
bool g_on = false, g_events = false;

struct Now { double cpu = 0; u64 count[MOST] = {}; };
struct Mine {
  Share* share = nullptr;
  int fd[MOST] = {-1, -1, -1, -1};   // the counts of all come from the first
  Work work = REST;
  Now since;
  double begun = 0, cpu = 0, in_line = 0;
};
thread_local Mine t_mine;

#if METER_EVENTS
// AMD's numbers, for Zen 3 and later. Cycles are those of the thread. Two threads
// next to each other count the same: where every second one has the kernel for
// AVX-512 that compares the two.
const Event ALWAYS[2] = {{0x076, 0x00}, {0x0c0, 0x00}};   // cycles; instructions
const Event EVENTS[4][2] = {
    {{0x024, 0x02}, {0x035, 0x00}},   // loads that waited until a store was in the cache; that took from one on its way
    {{0x045, 0xf0}, {0x045, 0x0f}},   // addresses that had to be looked up in memory; that the second level knew
    {{0x043, 0x48}, {0x043, 0x02}},   // lines that were waited for, from main memory; from the third level
    {{0x0d6, 0xa2}, {0x0c3, 0x00}},   // cycles in which none was completed: a load was not there; branches not foretold
};

void cpuid(u32 leaf, u32 r[4]) { asm volatile("cpuid" : "=a"(r[0]), "=b"(r[1]), "=c"(r[2]), "=d"(r[3]) : "a"(leaf), "c"(0)); }
// How many counters a thread may take here: 0 if the numbers mean something else.
// One is for who counts for the whole program, and one Linux may have taken.
u32 counters() {
  u32 r[4];
  cpuid(0, r);
  if (r[1] != 0x68747541u) return 0;   // "Auth"
  cpuid(1, r);
  if ((r[0] >> 8 & 15) + (r[0] >> 20 & 255) < 0x19) return 0;
  cpuid(0x80000001u, r);
  return r[2] >> 23 & 1 ? MOST : 2;   // six, or only four
}

// -1 if the system does not want to. The attributes are Linux's struct
// perf_event_attr, as far as its first version goes.
int open_event(u32 type, u64 config, int group) {
  u64 attr[8] = {};
  const u32 first[2] = {type, sizeof attr};
  memcpy(attr, first, sizeof first);
  attr[1] = config;
  attr[4] = 8 | 1 | 2;           // read all of a group at once, and for how long it was counted
  attr[5] = 1u << 5 | 1u << 6;   // not what the system does
  return (int)syscall(SYS_perf_event_open, attr, 0, -1, group, 8ul);
}
#endif

// For how long this thread has been ready to run while there was no processor for
// it, as far as Linux says.
double in_line() {
  char text[128];
  unsigned long long ran, waited;
  return small_file("/proc/thread-self/schedstat", text, sizeof text) && sscanf(text, "%llu %llu", &ran, &waited) == 2 ? (double)waited * 1e-9 : 0;
}

Now now(int fd) {
  Now n;
  timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  n.cpu = (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
#if METER_EVENTS
  u64 r[3 + MOST];   // how many, for how long there was reason to count, for how long it was done, and the numbers
  if (fd >= 0 && read(fd, r, sizeof r) >= (ssize_t)(3 * sizeof(u64)) && r[0] <= MOST && r[2]) {
    for (u32 i = 0; i < r[0]; i++) n.count[i] = r[1] == r[2] ? r[3 + i] : (u64)((double)r[3 + i] * ((double)r[1] / (double)r[2]));
    if (r[1] != r[2] && t_mine.share) t_mine.share->shared = true;
  }
#else
  (void)fd;
#endif
  return n;
}

}  // namespace

void expect(bool events) {
  g_on = true;
  g_events = events;
}

void begin(u32 thread, Phase phase, Work work) {
  Mine& m = t_mine;
  if (!g_on || thread >= THREADS) return;
  m.share = &g_shares[phase][thread];
  m.work = work;
#if METER_EVENTS
  static const char* const test = getenv("PLU_EVENTS");   // testing: what Linux itself counts
  static const u32 room = test ? MOST : counters();
  if (g_events && room) {
    const Event* const e = EVENTS[thread / 2 % 4];
    const Event hard[MOST] = {ALWAYS[0], ALWAYS[1], e[0], e[1]};
    const Event soft[MOST] = {{2, 0}, {3, 0}, {5, 0}, {6, 0}};   // page faults, changes to another thread, small faults, large ones
    const auto config = [](Event x) { return (u64)(x.code & 255) | (u64)x.mask << 8 | (u64)(x.code >> 8) << 32; };
    u32 k = 0;
    for (; k < room; k++) {
      const Event x = test ? soft[k] : hard[k];
      m.fd[k] = open_event(test ? 1 : 4, config(x), k ? m.fd[0] : -1);
      if (m.fd[k] < 0) break;
      m.share->event[k] = x;
    }
    m.share->counters = k;
  }
#endif
  m.since = now(m.fd[0]);
  m.begun = now_seconds();
  m.cpu = m.since.cpu;
  m.in_line = in_line();
}

void change(Work work) {
  Mine& m = t_mine;
  if (!m.share) return;
  const Now n = now(m.fd[0]);
  m.share->cpu[m.work] += n.cpu - m.since.cpu;
  // Where the numbers are estimates, one may be below the one before: then nothing is
  // added until it is above that again.
  for (u32 i = 0; i < MOST; i++) {
    if (n.count[i] <= m.since.count[i]) continue;
    m.share->count[m.work][i] += n.count[i] - m.since.count[i];
    m.since.count[i] = n.count[i];
  }
  m.since.cpu = n.cpu;
  m.work = work;
}

void end() {
  Mine& m = t_mine;
  if (!m.share) return;
  change(REST);
  m.share->away = now_seconds() - m.begun - (m.since.cpu - m.cpu);
  m.share->in_line = in_line() - m.in_line;
  for (u32 i = MOST; i--;)
    if (m.fd[i] >= 0) close(m.fd[i]);
  m = Mine();
}

void checked(u32 thread, const Checked& what) {
  if (!g_on || thread >= THREADS) return;
  g_checked[thread] = what;
#ifdef __linux__
  g_checked[thread].processor = sched_getcpu();
#endif
}

// In millions, by the number of the event and its mask.
static void tell_counts(const Share& s, Work work) {
  for (u32 i = 0; i < s.counters; i++) {
    const Event e = s.event[i];
    fprintf(stderr, "%s%x", i ? ", " : s.shared ? " (about " : " (", e.code);
    if (e.mask) fprintf(stderr, "/%x", e.mask);
    fprintf(stderr, " %.3fM", (double)s.count[work][i] * 1e-6);
  }
  if (s.counters) fprintf(stderr, ")");
}

void tell() {
  double last = 0;
  for (const Checked& c : g_checked) last = c.done > last ? c.done : last;
  for (u32 t = 0; t < THREADS; t++) {
    const Share &a = g_shares[READING][t], &b = g_shares[AFTERWARDS][t];
    if (a.cpu[TEXT] + a.cpu[REST] + b.cpu[REST] == 0) continue;
    fprintf(stderr, "; thread %u: %.3f s with the text", t, a.cpu[TEXT]);
    tell_counts(a, TEXT);
    fprintf(stderr, ", %.3f s besides", a.cpu[REST]);
    tell_counts(a, REST);
    fprintf(stderr, ", %.0f ms away and %.0f of them in line", 1e3 * a.away, 1e3 * a.in_line);
    fprintf(stderr, ", %.3f s afterwards", b.cpu[REST]);
    tell_counts(b, REST);
    fprintf(stderr, ", %.0f ms away and %.0f of them in line", 1e3 * b.away, 1e3 * b.in_line);
    const Checked& c = g_checked[t];
    if (c.done == 0) continue;
    fprintf(stderr, ", %.3fM steps%s for %llu records of %.3fM rows with %llu and %llu restarts, done %.1f ms before the last on processor %d",
            (double)c.steps * 1e-6, c.wide ? " with AVX-512" : "",
            (unsigned long long)c.records, (double)c.rows * 1e-6, (unsigned long long)c.restarts,
            (unsigned long long)c.open_restarts, 1e3 * (last - c.done), c.processor);
  }
}

}  // namespace meter
