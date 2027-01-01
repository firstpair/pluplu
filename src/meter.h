// What the threads did with their time, for main's report on large files.
//
// A processor counts what its threads wait for, and Linux lets a program ask for
// these numbers about itself. Of its six counters a thread takes four, for cycles,
// instructions and two events more: then nobody who counts for the whole program
// has to share. So a run on a machine that one cannot log in to tells what held it
// up there, and which of the two fast kernels waits for what.
#pragma once
#include "base.h"

namespace meter {
enum Work : u32 { TEXT, REST };      // a thread parses, or does anything else
enum Phase : u32 { READING, AFTERWARDS };

// Before the threads are there. Without it nothing is measured. `events`: the
// file is so large that it does not matter what counting costs.
void expect(bool events);
// By the thread itself, whose number is below so many.
static const u32 THREADS = 64;
void begin(u32 thread, Phase phase, Work work);
void change(Work work);
void end();
// What the fast kernel of that thread did, all in all, and when it had nothing left
// to do.
struct Checked {
  u64 steps = 0, records = 0, rows = 0;
  u64 restarts = 0, open_restarts = 0;   // with all values, with those that mention a local
  double done = 0;                       // by now_seconds()
  bool wide = false;                     // the one for AVX-512
  int processor = -1;                    // where the thread was then
};
void checked(u32 thread, const Checked& what);

void tell();
}  // namespace meter
