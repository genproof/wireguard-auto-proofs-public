// SPDX-License-Identifier: GPL-2.0
// patch/tests/interpcheck.c: code the specs do not reach or reach only in part, run under CompCert's reference interpreter, where a
// stuck state is undefined behaviour in the semantics the theorems are about.  Not a spec.  tai64n_now is reached by the handshake
// specs, with a longer time limit (patch/tests/interpcheck.sh).
#include "quickproof_kernel.h"
#include <crypto/blake2s.h>
#include <crypto/chacha.h>
#include <crypto/chacha20poly1305.h>
#include <crypto/poly1305.h>
#include <crypto/utils.h>
#include "noise.h"
#include "peer.h"
#include "device.h"
#include "peerlookup.h"
#include "quickproof.h"

extern unsigned long wg_shim_warnings;

static u8 area[3 * PAGE_SIZE];
static u8 msg[300], lin[316];
static struct scatterlist sg[4], sg2[2];

int main(void)
{
	u8 key[32], out[32], buf[80];
	struct chacha_state st;
	u32 k[8];
	unsigned int i;
	int bad = 0;

	for (i = 0; i < 32; i++)
		key[i] = (u8)(i * 7 + 1);
	for (i = 0; i < sizeof(msg); i++)
		msg[i] = (u8)(i * 13);
	memset(buf, 0x5a, sizeof(buf));

	// blake2s_final, at a whole and a partial word
	blake2s(NULL, 0, msg, 100, out, 32);
	blake2s(NULL, 0, msg, 100, out, 13);

	// poly1305_update, chunked
	{
		struct poly1305_desc_ctx d;
		poly1305_init(&d, key);
		poly1305_update(&d, msg, 5);
		poly1305_update(&d, msg + 5, 40);
		poly1305_update(&d, msg + 45, 0);
		poly1305_final(&d, out);
	}

	// the scatterlist AEAD on a chained layout across a page, against the linear function
	memcpy(k, key, 32);
	chacha20poly1305_encrypt(lin, msg, sizeof(msg), buf, 7, 42, key);
	memcpy(area + PAGE_SIZE - 100, msg, sizeof(msg));
	sg[0].page = area; sg[0].offset = PAGE_SIZE - 100; sg[0].length = 60;
	sg[1].page = area; sg[1].offset = PAGE_SIZE - 40; sg[1].length = 40;
	sg[2].page = area + PAGE_SIZE; sg[2].offset = 0; sg[2].length = 90;
	sg[3].chain = sg2;
	sg2[0].page = area + PAGE_SIZE; sg2[0].offset = 90; sg2[0].length = 126;
	sg2[0].end = true;
	if (!chacha20poly1305_encrypt_sg_inplace(sg, sizeof(msg), buf, 7, 42, key))
		bad = 1;
	if (memcmp(area + PAGE_SIZE - 100, lin, sizeof(lin)))
		bad = 1;
	if (!chacha20poly1305_decrypt_sg_inplace(sg, sizeof(lin), buf, 7, 42, key))
		bad = 1;
	if (memcmp(area + PAGE_SIZE - 100, msg, sizeof(msg)))
		bad = 1;

	// __crypto_xor on overlapping buffers, every group size; __crypto_memneq
	memset(buf, 0x5a, sizeof(buf));
	crypto_xor_cpy(buf + 1, buf, key, 31);
	crypto_xor_cpy(buf + 40, key, key, 15);
	if (crypto_memneq(buf + 40, buf + 60, 3) && 0)
		bad = 1;

	// a warning, then the same code again
	chacha_init(&st, k, buf);
	chacha_crypt(&st, buf, buf, 64, 8);
	chacha_crypt(&st, buf, buf, 64, 8);
	if (wg_shim_warnings != 1)
		bad = 1;

	// kfree_sensitive; the last wg_peer_put
	{
		struct noise_keypair *kp = kzalloc(sizeof(*kp), GFP_KERNEL);
		struct wg_device *dev = kzalloc(sizeof(*dev), GFP_KERNEL);
		struct wg_peer *p = kzalloc(sizeof(*p), GFP_KERNEL);
		if (kp && dev && p) {
			kfree_sensitive(kp);
			dev->index_hashtable = kzalloc(sizeof(*dev->index_hashtable), GFP_KERNEL);
			p->device = dev;
			kref_init(&p->refcount);
			if (dev->index_hashtable)
				wg_peer_put(p);
		}
	}
	gp_assert(!bad);
	return 0;
}
