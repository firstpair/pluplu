#include "meter.h"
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

struct Share {              // what one thread did in one phase
  double cpu[2] = {};       // seconds, by the kind of work
  u64 count[2][2] = {};
  Event event[2] = {};      // what was counted
  bool counted = false;
};
Share g_shares[2][THREADS];
struct { u64 steps; bool wide; } g_checked[THREADS];
bool g_on = false, g_events = false;

struct Now { double cpu = 0; u64 count[2] = {}; };
struct Mine {
  Share* share = nullptr;
  int fd = -1, second = -1;   // where the counts come from; and what else is to be closed
  Work work = REST;
  Now since;
};
thread_local Mine t_mine;

#if METER_EVENTS
// AMD's numbers, for Zen 3 and later. Cycles are those of the thread.
const Event EVENTS[2][8][2] = {
    {
        {{0x076, 0x00}, {0x0c0, 0x00}},   // cycles; instructions
        {{0x0d6, 0xa2}, {0x0d6, 0x1b}},   // cycles in which none was completed: a load was not there; all of these
        {{0x1a0, 0x01}, {0x1a0, 0x1e}},   // room for operations that stayed empty: none were decoded; none could begin
        {{0x1a0, 0x60}, {0x0c3, 0x00}},   // it went to the other thread of the core; branches not foretold
        {{0x043, 0x01}, {0x043, 0x02}},   // lines that were waited for, from the second level; from the third
        {{0x043, 0x48}, {0x044, 0x48}},   // from main memory; all lines from there
        {{0x045, 0xf0}, {0x045, 0x0f}},   // addresses that had to be looked up in memory; that the second level knew
        {{0x18e, 0x18}, {0x0d6, 0x01}},   // code that the first level did not have; cycles with nothing to complete
    },
    {
        {{0x076, 0x00}, {0x0c0, 0x00}},
        {{0x024, 0x02}, {0x035, 0x00}},   // loads that waited until a store was in the cache; that took from one on its way
        {{0x0d6, 0x10}, {0x0d6, 0x02}},   // nothing completed: it was the other thread's turn; the first was not done
        {{0x059, 0x48}, {0x059, 0x02}},   // lines that the program asked for ahead, from main memory; from the third level
        {{0x05a, 0x48}, {0x05a, 0x02}},   // that the processor asked for ahead
        {{0x082, 0x00}, {0x083, 0x00}},   // code from the second level; from beyond
        {{0x0aa, 0x01}, {0x0aa, 0x02}},   // operations that were decoded; that were known from before
        {{0x0af, 0x20}, {0x0ae, 0x02}},   // no room for more: operations not completed; loads
    },
};

bool known_processor() {
  u32 a, b, c, d;
  asm volatile("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(0), "c"(0));
  if (b != 0x68747541u) return false;   // "Auth"
  asm volatile("cpuid" : "=a"(a), "=b"(b), "=c"(c), "=d"(d) : "a"(1), "c"(0));
  return (a >> 8 & 15) + (a >> 20 & 255) >= 0x19;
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

Now now(int fd) {
  Now n;
  timespec t;
  clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  n.cpu = (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
#if METER_EVENTS
  u64 r[5];   // how many, for how long there was reason to count, for how long it was done, and the numbers
  if (fd >= 0 && read(fd, r, sizeof r) == (ssize_t)sizeof r && r[0] == 2 && r[2])
    for (u32 i = 0; i < 2; i++) n.count[i] = r[1] == r[2] ? r[3 + i] : (u64)((double)r[3 + i] * ((double)r[1] / (double)r[2]));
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
  m.fd = m.second = -1;
#if METER_EVENTS
  static const char* const test = getenv("PLU_EVENTS");   // testing: what Linux itself counts
  static const bool known = known_processor();
  if (g_events && (test || known)) {
    const Event* const e = EVENTS[phase][thread % 8];
    const Event soft[2] = {{2, 0}, {3, 0}};   // page faults; changes to another thread
    const auto config = [](Event x) { return (u64)(x.code & 255) | (u64)x.mask << 8 | (u64)(x.code >> 8) << 32; };
    const u32 type = test ? 1 : 4;
    const Event* const use = test ? soft : e;
    m.fd = open_event(type, config(use[0]), -1);
    if (m.fd >= 0) m.second = open_event(type, config(use[1]), m.fd);
    if (m.second >= 0) {
      m.share->event[0] = use[0];
      m.share->event[1] = use[1];
      m.share->counted = true;
    } else if (m.fd >= 0) {
      close(m.fd);
      m.fd = -1;
    }
  }
#endif
  m.since = now(m.fd);
}

void change(Work work) {
  Mine& m = t_mine;
  if (!m.share) return;
  const Now n = now(m.fd);
  m.share->cpu[m.work] += n.cpu - m.since.cpu;
  for (u32 i = 0; i < 2; i++) m.share->count[m.work][i] += n.count[i] - m.since.count[i];
  m.since = n;
  m.work = work;
}

void end() {
  Mine& m = t_mine;
  if (!m.share) return;
  change(REST);
  if (m.fd >= 0) {
    close(m.second);
    close(m.fd);
  }
  m = Mine();
}

void checked(u32 thread, u64 steps, bool wide) {
  if (!g_on || thread >= THREADS) return;
  g_checked[thread].steps = steps;
  g_checked[thread].wide = wide;
}

// In millions, by the number of the event and its mask.
static void tell_counts(const Share& s, Work work) {
  if (!s.counted) return;
  for (u32 i = 0; i < 2; i++) {
    const Event e = s.event[i];
    fprintf(stderr, "%s%x", i ? ", " : " (", e.code);
    if (e.mask) fprintf(stderr, "/%x", e.mask);
    fprintf(stderr, " %.3fM", (double)s.count[work][i] * 1e-6);
  }
  fprintf(stderr, ")");
}

void tell() {
  for (u32 t = 0; t < THREADS; t++) {
    const Share &a = g_shares[READING][t], &b = g_shares[AFTERWARDS][t];
    if (a.cpu[TEXT] + a.cpu[REST] + b.cpu[REST] == 0) continue;
    fprintf(stderr, "; thread %u: %.3f s with the text", t, a.cpu[TEXT]);
    tell_counts(a, TEXT);
    fprintf(stderr, ", %.3f s besides", a.cpu[REST]);
    tell_counts(a, REST);
    fprintf(stderr, ", %.3f s afterwards", b.cpu[REST]);
    tell_counts(b, REST);
    if (const u64 n = g_checked[t].steps) fprintf(stderr, ", %.3fM steps%s", (double)n * 1e-6, g_checked[t].wide ? " with AVX-512" : "");
  }
}

}  // namespace meter
