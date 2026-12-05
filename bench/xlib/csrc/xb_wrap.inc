/* Exported wrappers around one mldsa-native build. Included after xb_all.inc with
 *   XB_NS   namespace prefix of the build (mldsap or mldsaa)
 *   XB_BE   short backend tag used in the exported names (p or a)
 * Every wrapper takes the security level (44, 65 or 87) and returns mldsa-native's int status; -1000 means "bad
 * level". The randomized entry points read their random bytes from xb_rng_buf (thread-local), set per call. */
#include <string.h>

#define XB_CAT_(a, b) a##b
#define XB_CAT(a, b) XB_CAT_(a, b)
#define XB_CAT3_(a, b, c) a##b##c
#define XB_CAT3(a, b, c) XB_CAT3_(a, b, c)
#define XB_EXPORT(name) XB_CAT3(xb_, XB_BE, XB_CAT(_, name))

/* mldsa-native symbol for a level: <XB_NS><level>_<fn> */
#define XB_SYM(lvl, fn) XB_CAT3(XB_NS, lvl, XB_CAT(_, fn))

static _Thread_local uint8_t xb_rng_buf[256];
static _Thread_local size_t xb_rng_len;
static _Thread_local size_t xb_rng_pos;

int XB_RNG_FN(uint8_t *ptr, size_t len)
{
  if (xb_rng_pos + len > xb_rng_len)
  {
    return -1; /* MLD_ERR_RNG_FAIL path: the harness asked for more than it supplied */
  }
  memcpy(ptr, xb_rng_buf + xb_rng_pos, len);
  xb_rng_pos += len;
  return 0;
}

static void xb_rng_set(const uint8_t *buf, size_t len)
{
  memcpy(xb_rng_buf, buf, len);
  xb_rng_len = len;
  xb_rng_pos = 0;
}

#define XB_SWITCH(lvl, call44, call65, call87) \
  switch (lvl)                                 \
  {                                            \
    case 44:                                   \
      return call44;                           \
    case 65:                                   \
      return call65;                           \
    case 87:                                   \
      return call87;                           \
    default:                                   \
      return -1000;                            \
  }

/* Algorithm 6 (KeyGen_internal) from a 32-byte seed. */
int XB_EXPORT(keypair_internal)(int lvl, uint8_t *pk, uint8_t *sk, const uint8_t *seed)
{
  XB_SWITCH(lvl, XB_SYM(44, keypair_internal)(pk, sk, seed), XB_SYM(65, keypair_internal)(pk, sk, seed),
            XB_SYM(87, keypair_internal)(pk, sk, seed))
}

/* Algorithm 1 (KeyGen): the 32-byte seed is drawn from the randombytes hook. */
int XB_EXPORT(keypair)(int lvl, uint8_t *pk, uint8_t *sk, const uint8_t *seed)
{
  xb_rng_set(seed, 32);
  XB_SWITCH(lvl, XB_SYM(44, keypair)(pk, sk), XB_SYM(65, keypair)(pk, sk), XB_SYM(87, keypair)(pk, sk))
}

/* Algorithm 7 (Sign_internal): explicit rnd, explicit prefix, not external mu. */
int XB_EXPORT(signature_internal)(int lvl, uint8_t *sig, const uint8_t *m, size_t mlen, const uint8_t *pre,
                                  size_t prelen, const uint8_t *rnd, const uint8_t *sk)
{
  XB_SWITCH(lvl, XB_SYM(44, signature_internal)(sig, m, mlen, pre, prelen, rnd, sk, 0),
            XB_SYM(65, signature_internal)(sig, m, mlen, pre, prelen, rnd, sk, 0),
            XB_SYM(87, signature_internal)(sig, m, mlen, pre, prelen, rnd, sk, 0))
}

/* Algorithm 2 (Sign): rnd comes from the randombytes hook. */
int XB_EXPORT(signature)(int lvl, uint8_t *sig, const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen,
                         const uint8_t *rnd, const uint8_t *sk)
{
  xb_rng_set(rnd, 32);
  XB_SWITCH(lvl, XB_SYM(44, signature)(sig, m, mlen, ctx, ctxlen, sk),
            XB_SYM(65, signature)(sig, m, mlen, ctx, ctxlen, sk), XB_SYM(87, signature)(sig, m, mlen, ctx, ctxlen, sk))
}

/* Algorithm 8 (Verify_internal) with explicit prefix. 0 = valid. */
int XB_EXPORT(verify_internal)(int lvl, const uint8_t *sig, const uint8_t *m, size_t mlen, const uint8_t *pre,
                               size_t prelen, const uint8_t *pk)
{
  XB_SWITCH(lvl, XB_SYM(44, verify_internal)(sig, m, mlen, pre, prelen, pk, 0),
            XB_SYM(65, verify_internal)(sig, m, mlen, pre, prelen, pk, 0),
            XB_SYM(87, verify_internal)(sig, m, mlen, pre, prelen, pk, 0))
}

/* Algorithm 3 (Verify). 0 = valid. */
int XB_EXPORT(verify)(int lvl, const uint8_t *sig, const uint8_t *m, size_t mlen, const uint8_t *ctx, size_t ctxlen,
                      const uint8_t *pk)
{
  XB_SWITCH(lvl, XB_SYM(44, verify)(sig, m, mlen, ctx, ctxlen, pk), XB_SYM(65, verify)(sig, m, mlen, ctx, ctxlen, pk),
            XB_SYM(87, verify)(sig, m, mlen, ctx, ctxlen, pk))
}

/* Secret-key validation and public-key recomputation (checks s1/s2 range, t0 and tr). 0 = valid. */
int XB_EXPORT(pk_from_sk)(int lvl, uint8_t *pk, const uint8_t *sk)
{
  XB_SWITCH(lvl, XB_SYM(44, pk_from_sk)(pk, sk), XB_SYM(65, pk_from_sk)(pk, sk), XB_SYM(87, pk_from_sk)(pk, sk))
}
