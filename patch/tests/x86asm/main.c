// SPDX-License-Identifier: GPL-2.0
/* patch/tests/x86asm/main.c: upstream's x86_64 assembly (A_) against this repository's generic C (G_), through the public
 * API, at each level of the kernel's own dispatch this CPU can run.  Prints one line per primitive and level. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8; typedef uint32_t u32; typedef uint64_t u64;
#define BOTH(r, n, ...) r A_##n(__VA_ARGS__); r G_##n(__VA_ARGS__);
BOTH(void, chacha, const u8 *, const u8 *, u8 *, const u8 *, const unsigned *, int, int, u32 *)
BOTH(void, hchacha, const u8 *, const u8 *, u32 *, int)
BOTH(void, poly1305, const u8 *, const u8 *, const unsigned *, int, u8 *)
BOTH(void, blake2s, const u8 *, unsigned, const u8 *, const unsigned *, int, u8 *, unsigned)
BOTH(int, curve25519, u8 *, const u8 *, const u8 *)
BOTH(int, curve25519_public, u8 *, const u8 *)
BOTH(void, aead, u8 *, const u8 *, unsigned, const u8 *, unsigned, u64, const u8 *)
void A_x86_set(int level);

static u64 rs = 0x9e3779b97f4a7c15ULL;
static u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(u8 *b, size_t n) { int k = rnd() % 16; for (size_t i = 0; i < n; i++) b[i] = k == 0 ? 0 : k == 1 ? 0xff : (u8)rnd(); }

#define MAX 20000
static u8 in[MAX + 64], oa[MAX + 64], og[MAX + 64];
static const char *names[] = { "dispatch off", "ssse3, avx, bmi2+adx", "avx2", "avx512" };

/* a length that often sits next to a boundary of the SIMD paths */
static unsigned len(void)
{
	static const unsigned edge[] = { 0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 191, 192, 255, 256, 257, 511, 512, 513, 1023, 1024, 4095, 4096, 4097, 8192 };
	switch (rnd() % 4) {
	case 0: return edge[rnd() % (sizeof(edge) / sizeof(edge[0]))];
	case 1: return rnd() % 600;
	case 2: return rnd() % 4100;
	default: return rnd() % MAX;
	}
}
static int cuts(unsigned *c, unsigned total, unsigned unit)
{
	int n = 0;
	while (n < 7 && total && (rnd() & 1)) {
		unsigned l = rnd() % (total + 1);
		if (unit)
			l -= l % unit;
		c[n++] = l;
		total -= l;
	}
	c[n++] = total;
	return n;
}

int main(int argc, char **argv)
{
	long iters = argc > 1 ? atol(argv[1]) : 200000, cv = argc > 2 ? atol(argv[2]) : 3000;
	int max = __builtin_cpu_supports("avx512vl") ? 3 : __builtin_cpu_supports("avx2") ? 2 : 1, bad = 0;
	for (int lv = 0; lv <= max; lv++) {
		long d[6] = { 0 };
		A_x86_set(lv);
		for (long i = 0; i < iters; i++) {
			u8 key[32], iv[16], ma[64], mg[64];
			unsigned c[8], n = len(), nr = (rnd() & 1) ? 20 : 12;
			int nc;
			u32 ca, cg, ha[8], hg[8];
			fill(key, 32); fill(iv, 16); fill(in, n);
			nc = cuts(c, n, 64);
			memset(oa, 0xee, n + 16); memset(og, 0xee, n + 16);
			A_chacha(key, iv, oa, in, c, nc, nr, &ca); G_chacha(key, iv, og, in, c, nc, nr, &cg);
			d[0] += ca != cg || memcmp(oa, og, n + 16);
			A_hchacha(key, iv, ha, nr); G_hchacha(key, iv, hg, nr);
			d[1] += memcmp(ha, hg, 32) != 0;
			nc = cuts(c, n, 0);
			A_poly1305(key, in, c, nc, ma); G_poly1305(key, in, c, nc, mg);
			d[2] += memcmp(ma, mg, 16) != 0;
			{ unsigned ol = 1 + rnd() % 32, kl = rnd() % 33;
			  memset(ma, 0xee, 64); memset(mg, 0xee, 64);
			  A_blake2s(key, kl, in, c, nc, ma, ol); G_blake2s(key, kl, in, c, nc, mg, ol);
			  d[3] += memcmp(ma, mg, 64) != 0; }
			{ unsigned al = rnd() % 100; u64 no = rnd();
			  if (n < MAX) {
				A_aead(oa, in, n, iv, al > 16 ? 16 : al, no, key); G_aead(og, in, n, iv, al > 16 ? 16 : al, no, key);
				d[4] += memcmp(oa, og, n + 16) != 0;
			  } }
		}
		for (long i = 0; i < cv; i++) {
			u8 s[32], p[32], a[32], g[32];
			int ra, rg;
			fill(s, 32); fill(p, 32);
			if (!(i & 15)) memset(p, 0, 32);
			memset(a, 0xee, 32); memset(g, 0xee, 32);
			ra = A_curve25519(a, s, p); rg = G_curve25519(g, s, p);
			d[5] += ra != rg || memcmp(a, g, 32);
			ra = A_curve25519_public(a, s); rg = G_curve25519_public(g, s);
			d[5] += ra != rg || memcmp(a, g, 32);
		}
		printf("%s: %ld iterations: chacha %ld differ, hchacha %ld, poly1305 %ld, blake2s %ld, aead %ld; curve25519 (%ld pairs) %ld\n",
		       names[lv], iters, d[0], d[1], d[2], d[3], d[4], cv, d[5]);
		for (int i = 0; i < 6; i++)
			bad |= d[i] != 0;
	}
	if (max < 3)
		printf("avx512: not run, this CPU has no avx512vl\n");
	return bad;
}
