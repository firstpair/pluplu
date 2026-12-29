// What the threads did with their time, for main's report on large files.
//
// A processor counts what its threads wait for, and Linux lets a program ask for
// these numbers about itself. Two at a time for each thread, others for each:
// then nobody who counts for the whole program has to share. So a run on a
// machine that one cannot log in to tells what held it up there.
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
// How many steps the kernel of that thread took, all in all, and whether it is
// the one for AVX-512.
void checked(u32 thread, u64 steps, bool wide);

void tell();
}  // namespace meter
