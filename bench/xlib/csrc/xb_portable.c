/* mldsa-native v2.1.0, portable C backend (no native arithmetic, no native FIPS 202). */
#define XB_NS xbmnp
#define XB_BE p
#define XB_RNG_FN xb_p_randombytes
#define MLD_CONFIG_FILE "xb_config.h"
#include "xb_all.inc"
#include "xb_wrap.inc"
