/* mldsa-native v2.1.0, x86_64 AVX2 backend (native arithmetic and Keccak). Built only for x86_64 Linux; the Rust side checks for AVX2 at run time before calling it. */
#define XB_NS xbmna
#define XB_BE a
#define XB_NATIVE 1
#define XB_RNG_FN xb_a_randombytes
#define MLD_CONFIG_FILE "xb_config.h"
#include "xb_all.inc"
#include "xb_wrap.inc"
