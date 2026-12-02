/* per-side wrapper of noise.c: reaches the static functions and lets the driver inject curve25519 failures */
#define curve25519 drv_curve25519
#define curve25519_generate_public drv_curve25519_generate_public
#include "noise.c"
#undef curve25519
#undef curve25519_generate_public
void drv_kdf(u8 *a, u8 *b, u8 *c, const u8 *d, size_t al, size_t bl, size_t cl, size_t dl, const u8 *ck)
{
	kdf(a, b, c, d, al, bl, cl, dl, ck);
}
void drv_hmac(u8 *out, const u8 *in, const u8 *key, size_t inlen, size_t keylen)
{
	hmac(out, in, key, inlen, keylen);
}
void drv_tai64n_now(u8 *o) { tai64n_now(o); }
void drv_noise_reset(void) { keypair_counter.counter = 0; }
