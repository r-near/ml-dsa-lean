// LD_PRELOAD shim (research only): wraps common libc functions and reports the first call of each that turns on
// XINUSE bit 2 (upper halves of ymm0-15 in use, i.e. AVX state left dirty without vzeroupper).
//   gcc -O2 -shared -fPIC -o dirty_shim.so dirty_shim.c -ldl
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include <sys/uio.h>
static __thread int busy;
static unsigned long long xinuse(void) { unsigned lo, hi; __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(1)); return ((unsigned long long)hi << 32) | lo; }
static void note(const char *fn, size_t n, unsigned long long before, unsigned long long after) {
  static int seen[64]; static const char *names[64]; static int k;
  if (!(after & 4) || (before & 4)) return;
  for (int i = 0; i < k; i++) if (names[i] == fn) { if (seen[i]++ < 3) goto pr; return; }
  if (k < 64) { names[k] = fn; seen[k++] = 1; }
pr: { char b[160]; int l = snprintf(b, sizeof b, "dirty_shim: %s(n=%zu) set XINUSE bit 2: %#llx -> %#llx\n", fn, n, before, after); syscall(1, 2, b, l); }
}
#define WRAP(ret, name, params, args, nexpr) \
  ret name params { static ret (*real) params; if (!real) real = (ret (*) params)dlsym(RTLD_NEXT, #name); \
    if (busy) return real args; busy = 1; unsigned long long xb_ = xinuse(); ret r_ = real args; unsigned long long xa_ = xinuse(); \
    note(#name, (size_t)(nexpr), xb_, xa_); busy = 0; return r_; }
WRAP(void *, memcpy, (void *d, const void *s, size_t n), (d, s, n), n)
WRAP(void *, memmove, (void *d, const void *s, size_t n), (d, s, n), n)
WRAP(void *, memset, (void *d, int c, size_t n), (d, c, n), n)
WRAP(void *, memchr, (const void *s, int c, size_t n), (s, c, n), n)
WRAP(void *, memrchr, (const void *s, int c, size_t n), (s, c, n), n)
WRAP(int, memcmp, (const void *a, const void *b, size_t n), (a, b, n), n)
WRAP(int, bcmp, (const void *a, const void *b, size_t n), (a, b, n), n)
WRAP(size_t, strlen, (const char *s), (s), 0)
WRAP(ssize_t, write, (int fd, const void *p, size_t n), (fd, p, n), n)
WRAP(ssize_t, writev, (int fd, const struct iovec *v, int c), (fd, v, c), c)
WRAP(void *, malloc, (size_t n), (n), n)
WRAP(void *, realloc, (void *p, size_t n), (p, n), n)
void free(void *p) { static void (*real)(void *); if (!real) real = (void (*)(void *))dlsym(RTLD_NEXT, "free");
  if (busy) { real(p); return; } busy = 1; unsigned long long b = xinuse(); real(p); unsigned long long a = xinuse(); note("free", 0, b, a); busy = 0; }
