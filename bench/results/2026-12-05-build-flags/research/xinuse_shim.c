// LD_PRELOAD shim (research only): reports the XSAVE in-use bitmap (XGETBV ECX=1; bit 2 = upper halves of ymm0-15 in
// use, 6 = ZMM_Hi256, 7 = Hi16_ZMM) at load and on clock_gettime calls (the first few, then at powers of two), and with
// SHIM_VZU=1 executes vzeroupper on every clock_gettime call (once per timing round in xbench's measure loop).
//   gcc -O2 -shared -fPIC -o xinuse_shim.so xinuse_shim.c -ldl
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <execinfo.h>
static int (*real_cg)(clockid_t, struct timespec *);
static unsigned long calls;
static int vzu;
static unsigned long long xinuse(void) { unsigned lo, hi; __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(1)); return ((unsigned long long)hi << 32) | lo; }
__attribute__((constructor)) static void init(void) {
  const char *m = getenv("SHIM_VZU"); vzu = m && *m == '1';
  fprintf(stderr, "shim: at load xinuse=%#llx vzu=%d\n", xinuse(), vzu);
}
int clock_gettime(clockid_t c, struct timespec *t) {
  unsigned long long x = xinuse();
  if (!real_cg) real_cg = (int (*)(clockid_t, struct timespec *))dlsym(RTLD_NEXT, "clock_gettime");
  static unsigned long long prev = ~0ULL;
  if (calls < 4 || (calls & (calls - 1)) == 0) fprintf(stderr, "shim: clock_gettime #%lu xinuse=%#llx\n", calls, x);
  if (prev != ~0ULL && (x & 4) != (prev & 4)) { // SHIM_TRACE-style: every change of bit 2, with the caller
    Dl_info di; void *ra = __builtin_return_address(0);
    if (dladdr(ra, &di)) fprintf(stderr, "shim: bit 2 %s at clock_gettime #%lu, caller %s+%#lx (offset %#lx in %s)\n", (x & 4) ? "SET" : "cleared", calls,
                                 di.dli_sname ? di.dli_sname : "?", (unsigned long)((char *)ra - (char *)di.dli_saddr), (unsigned long)((char *)ra - (char *)di.dli_fbase), di.dli_fname);
  }
  if (prev != ~0ULL && (x & 4) && !(prev & 4)) {
    void *bt[24]; int n = backtrace(bt, 24);
    for (int i = 0; i < n; i++) { Dl_info d; if (dladdr(bt[i], &d)) fprintf(stderr, "shim:   frame %d offset %#lx in %s\n", i, (unsigned long)((char *)bt[i] - (char *)d.dli_fbase), d.dli_fname); }
  }
  prev = x;
  calls++;
  if (vzu) __asm__ volatile("vzeroupper");
  return real_cg(c, t);
}
