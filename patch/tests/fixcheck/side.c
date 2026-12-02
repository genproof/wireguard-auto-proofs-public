// SPDX-License-Identifier: GPL-2.0
/* patch/tests/fixcheck/side.c: one copy per side, S being U_ on upstream's text and F_ on this repository's.  A size_t goes in,
 * as from any caller; against upstream's unsigned int parameter it is converted. */
#include "quickproof_kernel.h"
#include <crypto/chacha.h>
#include <crypto/poly1305.h>
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define S(n) CAT(SIDE, n)
static struct poly1305_desc_ctx d;
void S(poly_start)(void)
{
	static const u8 key[32];
	poly1305_init(&d, key);
}
void S(poly_update)(const u8 *src, size_t n) { poly1305_update(&d, src, n); }
unsigned int S(poly_buflen)(void) { return d.buflen; }
const u8 *S(poly_buf)(void) { return d.buf; }
void S(chacha)(u8 *dst, const u8 *src, size_t n, int nr)
{
	static struct chacha_state st;
	chacha_crypt(&st, dst, src, n, nr);
}
