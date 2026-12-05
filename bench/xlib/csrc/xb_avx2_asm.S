/* Assembly half of the mldsa-native v2.1.0 avx2 backend, same configuration as xb_avx2.c. */
#define XB_NS xbmna
#define XB_NATIVE 1
#define XB_RNG_FN xb_a_randombytes
#define MLD_CONFIG_FILE "xb_config.h"
#define MLD_CONFIG_MULTILEVEL_WITH_SHARED
#include "mldsa_native_asm.S"
