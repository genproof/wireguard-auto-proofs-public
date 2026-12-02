/* patch/tests/fixcheck/stub/chacha.h: lib/crypto/chacha.c's arch hook, recording its calls */
#include "record.h"
static void chacha_crypt_arch(struct chacha_state *state, u8 *dst, const u8 *src, unsigned int bytes, int nrounds)
{
	(void)state;
	fix_record(2, src, dst, bytes, nrounds);
}
static void hchacha_block_arch(const struct chacha_state *state, u32 out[HCHACHA_OUT_WORDS], int nrounds)
{
	(void)state; (void)out; (void)nrounds;
}
