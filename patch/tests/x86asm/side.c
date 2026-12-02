// SPDX-License-Identifier: GPL-2.0
/* patch/tests/x86asm/side.c: the public API of the primitives behind plain signatures, one copy per side, S_ being A_ on
 * upstream's x86_64 code and G_ on this repository's generic C. */
#include "quickproof_kernel.h"
#include <crypto/blake2s.h>
#include <crypto/chacha.h>
#include <crypto/chacha20poly1305.h>
#include <crypto/curve25519.h>
#include <crypto/poly1305.h>
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define S(n) CAT(SIDE, n)

void S(chacha)(const u8 *key, const u8 *iv, u8 *dst, const u8 *src, const unsigned *cuts, int ncuts, int nr, u32 *ctr)
{
	struct chacha_state st;
	u32 k[8];
	memcpy(k, key, 32);
	chacha_init(&st, k, iv);
	for (int i = 0; i < ncuts; i++) {     /* whole blocks but in the last call: chacha_crypt keeps no partial block */
		chacha_crypt(&st, dst, src, cuts[i], nr);
		dst += cuts[i];
		src += cuts[i];
	}
	*ctr = st.x[12];
}

void S(hchacha)(const u8 *key, const u8 *iv, u32 *out, int nr)
{
	struct chacha_state st;
	u32 k[8];
	memcpy(k, key, 32);
	chacha_init(&st, k, iv);
	hchacha_block(&st, out, nr);
}

void S(poly1305)(const u8 *key, const u8 *m, const unsigned *cuts, int ncuts, u8 *mac)
{
	struct poly1305_desc_ctx d;
	poly1305_init(&d, key);
	for (int i = 0; i < ncuts; i++) {
		poly1305_update(&d, m, cuts[i]);
		m += cuts[i];
	}
	poly1305_final(&d, mac);
}

void S(blake2s)(const u8 *key, unsigned keylen, const u8 *m, const unsigned *cuts, int ncuts, u8 *out, unsigned outlen)
{
	struct blake2s_ctx c;
	if (keylen)
		blake2s_init_key(&c, outlen, key, keylen);
	else
		blake2s_init(&c, outlen);
	for (int i = 0; i < ncuts; i++) {
		blake2s_update(&c, m, cuts[i]);
		m += cuts[i];
	}
	blake2s_final(&c, out);
}

int S(curve25519)(u8 *out, const u8 *secret, const u8 *point)
{
	return curve25519(out, secret, point);
}

int S(curve25519_public)(u8 *out, const u8 *secret)
{
	return curve25519_generate_public(out, secret);
}

void S(aead)(u8 *dst, const u8 *src, unsigned n, const u8 *ad, unsigned adlen, u64 nonce, const u8 *key)
{
	chacha20poly1305_encrypt(dst, src, n, ad, adlen, nonce, key);
}
