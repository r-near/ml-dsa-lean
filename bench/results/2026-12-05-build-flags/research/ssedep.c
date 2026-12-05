// Probe: do legacy-SSE (non-VEX) instructions carry a false dependency on the destination register's previous value,
// and does that depend on the process's vector-state history? Research only; x86_64 Linux, gcc.
//   gcc -O2 -o ssedep ssedep.c && taskset -c N ./ssedep [order]
// Loop body (K times): movdqa %xmm0,%xmm1 ; pmuludq %xmm2,%xmm1  -- each pair overwrites xmm1, so architecturally the
// pairs are independent (throughput bound). If the movdqa merges with xmm1's old upper bits, consecutive pairs form one
// dependency chain (latency bound: 1 + pmuludq latency per pair). The VEX loop (vmovdqa/vpmuludq, xmm) zeroes the
// upper bits and is the reference. Cycles per pair are estimated from ns at the measured clock.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
#define N 100000000L

static double sse_loop(void) {
  double t = now();
  for (long i = 0; i < N / 8; i++)
    __asm__ volatile(
      "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      ::: "xmm1");
  return (now() - t) / N * 1e9;
}
// Same, but the pair writes with a legacy ALU op that has no source dependency other than xmm0: pshufd imm, xmm0 -> xmm1.
static double sse_shuf_loop(void) {
  double t = now();
  for (long i = 0; i < N / 8; i++)
    __asm__ volatile(
      "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "pshufd $0x1b,%%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      ::: "xmm1");
  return (now() - t) / N * 1e9;
}
static double vex_loop(void) {
  double t = now();
  for (long i = 0; i < N / 8; i++)
    __asm__ volatile(
      "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t" "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t"
      "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t" "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t"
      "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t" "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t"
      "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t" "vmovdqa %%xmm0,%%xmm1\n\tvpmuludq %%xmm2,%%xmm1,%%xmm1\n\t"
      ::: "xmm1");
  return (now() - t) / N * 1e9;
}
// Dependent chain reference: pmuludq xmm1 <- xmm1 * xmm2, latency bound by construction.
static double chain_loop(void) {
  double t = now();
  for (long i = 0; i < N / 8; i++)
    __asm__ volatile(
      "pmuludq %%xmm2,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      "pmuludq %%xmm2,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
      ::: "xmm1");
  return (now() - t) / N * 1e9;
}
static unsigned long long xinuse(void) { unsigned lo, hi; __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(1)); return ((unsigned long long)hi << 32) | lo; }
// 'L': SECS seconds of the legacy loop with no calls in between except clock reads; prints every change of XINUSE bit 2
// and of the speed (cycles per pair, at 3.4 GHz), and a summary. 'V': the same with vzeroupper before every slice.
static void long_run(int vzu, double secs) {
  double t0 = now(), last = -1; unsigned long long lastx = ~0ULL; long slices = 0, dirty = 0, slow = 0;
  while (now() - t0 < secs) {
    if (vzu) __asm__ volatile("vzeroupper");
    unsigned long long x = xinuse();
    double t = now();
    for (long i = 0; i < 1000000L / 8; i++)
      __asm__ volatile("movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
                       "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
                       "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t"
                       "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" "movdqa %%xmm0,%%xmm1\n\tpmuludq %%xmm2,%%xmm1\n\t" ::: "xmm1");
    double cyc = (now() - t) / 1e6 * 1e9 * 3.4;
    unsigned long long x2 = xinuse();
    slices++; dirty += (x2 & 4) != 0; slow += cyc > 2.0;
    int sp = cyc > 2.0;
    if ((x2 & 4) != (lastx & 4) || sp != (last > 2.0)) {
      printf("  t=%7.3fs xinuse before %#llx after %#llx, %.2f cycles/pair\n", now() - t0, x, x2, cyc); fflush(stdout);
    }
    lastx = x2; last = cyc;
  }
  printf("%s: %ld slices of 1M pairs in %.0f s, %ld ended with XINUSE bit 2 set, %ld slow (> 2 cycles/pair)\n",
         vzu ? "with vzeroupper per slice" : "no vzeroupper", slices, secs, dirty, slow);
  fflush(stdout);
}
static double ghz(void) { // dependent add chain, as bench/ measures the clock
  uint64_t x = 0; double t = now();
  for (long i = 0; i < N; i++) __asm__ volatile("add $1,%0" : "+r"(x));
  return N / (now() - t) / 1e9;
}
static void report(const char *state) {
  double f = ghz();
  double a = sse_loop(), s = sse_shuf_loop(), v = vex_loop(), c = chain_loop();
  printf("%-44s clock %.2f GHz | cycles/pair: legacy movdqa+pmuludq %.2f, legacy pshufd+pmuludq %.2f, VEX %.2f | dependent pmuludq %.2f\n",
         state, f, a * f, s * f, v * f, c * f);
  fflush(stdout);
}
int main(int argc, char **argv) {
  const char *order = argc > 1 ? argv[1] : "f z d z y Z";
  for (const char *p = order; *p; p++) {
    switch (*p) {
      case 'f': report("fresh process"); break;
      case 'z': __asm__ volatile("vzeroupper"); report("after vzeroupper"); break;
      case 'Z': __asm__ volatile("vzeroall"); report("after vzeroall"); break;
      case 'd': __asm__ volatile("vpaddd %%ymm3,%%ymm3,%%ymm3" ::: "xmm3"); report("after vpaddd ymm3 (dirty upper, no vzeroupper)"); break;
      case 'y': __asm__ volatile("vpaddd %%ymm1,%%ymm1,%%ymm1" ::: "xmm1"); report("after vpaddd ymm1 (dirty upper of xmm1)"); break;
      case 'e': __asm__ volatile("vpaddd %%zmm1,%%zmm1,%%zmm1" ::: "xmm1"); report("after vpaddd zmm1 (AVX-512, dirty)"); break;
      case 'h': __asm__ volatile("vpaddd %ymm16,%ymm16,%ymm16"); report("after vpaddd ymm16 (EVEX, upper bank, no vzeroupper)"); break;
      case 'H': __asm__ volatile("vmovdqu64 %xmm0,%xmm17"); report("after vmovdqu64 xmm0->xmm17 (EVEX xmm write)"); break;
      case 'm': { static char a[4096], b[4096]; memcpy(a, b, sizeof a); __asm__ volatile("" ::: "memory"); report("after glibc memcpy 4096 B"); break; }
      case 's': { static char a[4096]; memset(a, 1, sizeof a); __asm__ volatile("" ::: "memory"); report("after glibc memset 4096 B"); break; }
      case 'L': long_run(0, 20); break;
      case 'V': long_run(1, 20); break;
      case 'x': __asm__ volatile("pxor %%xmm1,%%xmm1" ::: "xmm1"); report("after pxor xmm1,xmm1 (legacy zero idiom)"); break;
      case 'X': __asm__ volatile("vpxor %%xmm1,%%xmm1,%%xmm1" ::: "xmm1"); report("after vpxor xmm1 (VEX zero, clears upper)"); break;
      default: break;
    }
  }
  return 0;
}
