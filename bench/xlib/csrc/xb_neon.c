/* mldsa-native v2.1.0, AArch64 backend (native arithmetic and Keccak, NEON assembly). Built only for aarch64. */
#define XB_NS xbmnn
#define XB_BE n
#define XB_NATIVE 1
#define XB_RNG_FN xb_n_randombytes
#define MLD_CONFIG_FILE "xb_config.h"
#include "xb_all.inc"
#include "xb_wrap.inc"
