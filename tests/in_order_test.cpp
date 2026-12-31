// InOrder of src/base.h: is a step ever left to nobody? Four threads, and in each
// round eight steps. Who makes one possible then comes to take it. If the order in
// `run` were a weaker one, one round in some thousands would end with a step that
// nobody has taken, and the reader would wait for its last chunk for ever.
//
//   c++ -std=c++23 -O2 tests/in_order_test.cpp src/base.cpp -o in_order_test -lpthread && ./in_order_test [SECONDS]
#include <time.h>
#include <thread>
#include "../src/base.h"

static const u32 THREADS = 4, STEPS = 8;
alignas(64) static std::atomic<u8> possible[STEPS];
alignas(64) static std::atomic<u32> ntaken{0};
alignas(64) static std::atomic<u32> next{0};
alignas(64) static InOrder steps;
alignas(64) static std::atomic<u64> round_no{0};
alignas(64) static std::atomic<u32> arrived{0};
static std::atomic<bool> over{false};
static u64 rounds = 0, left = 0;

static double seconds() {
  timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}
template <class F> static void until(F&& f) {
  for (u32 n = 1; !f(); n++)
    if (n % 4096 == 0) std::this_thread::yield();   // there may be fewer processors
}

static void take_part(u32 thread, double end) {
  u32 seed = 12345 + 977 * thread;
  for (u64 k = 1;; k++) {
    if (thread) {
      arrived.fetch_add(1);
      until([&] { return round_no.load() == k; });
    } else {
      until([] { return arrived.load() == THREADS - 1; });
      if (k > 1) {
        rounds++;
        left += ntaken.load() != STEPS;
      }
      for (std::atomic<u8>& p : possible) p.store(0);
      ntaken.store(0);
      next.store(0);
      arrived.store(0);
      if (k % 64 == 0 && seconds() > end) over.store(true);
      round_no.store(k);
    }
    if (over.load()) return;
    for (u32 i; (i = next.fetch_add(1)) < STEPS;) {
      seed = seed * 1103515245u + 12345u;
      for (volatile u32 w = (seed >> 16) % 64; w; w = w - 1) {}
      possible[i].store(1);
      steps.run([] { const u32 n = ntaken.load(); return n < STEPS && possible[n].load(); },
                [] { ntaken.fetch_add(1); return true; });
    }
  }
}

int main(int argc, char** argv) {
  const double end = seconds() + (argc > 1 ? atof(argv[1]) : 5);
  std::thread others[THREADS - 1];
  for (u32 i = 1; i < THREADS; i++) others[i - 1] = std::thread(take_part, i, end);
  take_part(0, end);
  for (std::thread& t : others) t.join();
  printf("%llu rounds, %llu of them with a step that nobody took\n", (unsigned long long)rounds, (unsigned long long)left);
  return left != 0;
}
