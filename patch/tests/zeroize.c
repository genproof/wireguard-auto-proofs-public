// SPDX-License-Identifier: GPL-2.0
// patch/tests/zeroize.c: erasure in the shim's native builds.  Not a law.
//   1. memzero_explicit must survive optimisation: after curve25519_generic returns, the frame it left on the stack
//      must not hold the clamped scalar (its copy `e` ends with memzero_explicit(&e, sizeof(e)); without the kernel's
//      barrier_data, gcc -O3 deletes that store);
//   2. kfree_sensitive must zero the keypair before freeing it, as mm/slab_common.c does (`free` is interposed).
#include "quickproof_kernel.h"
#include <crypto/curve25519.h>
#include "noise.h"
#include <stdio.h>
#include <string.h>

uint8_t nondet_u8(void) { return 0; }
uint32_t nondet_u32(void) { return 0; }
size_t nondet_size(void) { return 0; }
void nondet_bytes(uint8_t *b, size_t n) { (void)b; (void)n; }

#define STACK 65536
static __attribute__((noinline)) void wipe(void)
{
	volatile u8 z[STACK];
	for (int i = 0; i < STACK; i++)
		z[i] = 0;
}
// the frame overlays what the callee left: reading it uninitialised is the point of the test
static __attribute__((noinline)) long scan(const u8 *pat, size_t n)
{
	volatile u8 z[STACK];
	const u8 *p = (const u8 *)z;
	long hits = 0;
	for (size_t i = 0; i + n <= STACK; i++)
		if (!memcmp(p + i, pat, n))
			hits++;
	return hits;
}

// wg_shim.c is built with -Dfree=t_free
static const u8 *t_seen;
static int t_clean;
void t_free(void *p)
{
	const u8 *b = p;
	t_clean = 1;
	for (size_t i = 0; i < sizeof(struct noise_keypair); i++)
		if (b[i])
			t_clean = 0;
	t_seen = p;
	free(p);
}

int main(void)
{
	static const u8 base[32] = { 9 };
	u8 s[32], pub[32];
	long hits;
	int bad = 0;
	void *k;

	for (int i = 0; i < 32; i++)
		s[i] = (u8)(0x40 + i);
	s[0] &= 248;
	s[31] = (s[31] & 127) | 64;
	wipe();
	curve25519_generic(pub, s, base);
	hits = scan(s, 32);
	printf("curve25519_generic: copies of the scalar left on the stack: %ld\n", hits);
	if (hits)
		bad = 1;

	k = kzalloc(sizeof(struct noise_keypair), GFP_KERNEL);
	memset(k, 0x5a, sizeof(struct noise_keypair));
	kfree_sensitive(k);
	printf("kfree_sensitive: zeroed before the free: %s\n", t_seen == k && t_clean ? "yes" : "NO");
	if (t_seen != k || !t_clean)
		bad = 1;
	return bad;
}
