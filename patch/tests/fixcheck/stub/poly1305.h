/* patch/tests/fixcheck/stub/poly1305.h: lib/crypto/poly1305.c's arch hook, recording its calls */
#include "record.h"
static void poly1305_block_init(struct poly1305_block_state *state, const u8 raw_key[POLY1305_BLOCK_SIZE])
{
	(void)state; (void)raw_key;
}
static void poly1305_blocks(struct poly1305_block_state *state, const u8 *src, unsigned int len, u32 padbit)
{
	(void)state;
	fix_record(1, src, 0, len, padbit);
}
static void poly1305_emit(const struct poly1305_state *state, u8 digest[POLY1305_DIGEST_SIZE], const u32 nonce[4])
{
	(void)state; (void)nonce;
	memset(digest, 0, POLY1305_DIGEST_SIZE);
}
