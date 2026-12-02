/* upstream's and the patched blake2s_final and curve25519_generic in one process */
int wg_shim_warn(void) { return 1; }
void nondet_bytes(unsigned char *b, unsigned long n) { (void)b; (void)n; }
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef uint8_t u8; typedef uint32_t u32; typedef uint64_t u64;
struct ctx { u32 h[8]; u32 t[2]; u32 f[2]; u8 buf[64]; unsigned buflen; unsigned outlen; };
void U_blake2s_final(struct ctx *, u8 *); void P_blake2s_final(struct ctx *, u8 *);
void U_curve25519_generic(u8 *, const u8 *, const u8 *); void P_curve25519_generic(u8 *, const u8 *, const u8 *);
static u64 rs = 0x9E3779B97F4A7C15ULL; static u64 r(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void fill(u8 *b, int n) { int k = r() % 8; for (int i = 0; i < n; i++) b[i] = k == 0 ? 0 : k == 1 ? 0xff : (u8)r(); if (k == 2) { memset(b, 0xff, n); b[0] = 0xed - r() % 20; b[31] = r() & 1 ? 0x7f : 0xff; } }
int main(int c, char **v) {
	long n13 = 0, b13 = 0, n21 = 0, b21 = 0;
	for (long it = 0; it < 1000000; it++) for (unsigned o = 0; o <= 32; o++) {
		struct ctx a, b; u8 x[40], y[40];
		if (it % 8) { if (o != it % 33) continue; }
		fill((u8 *)&a, sizeof a < 32 ? 0 : 32); for (unsigned i = 0; i < sizeof a; i++) ((u8 *)&a)[i] = (u8)r();
		a.buflen = r() % 65; a.outlen = o; memcpy(&b, &a, sizeof a); memset(x, 0xee, 40); memset(y, 0xee, 40);
		U_blake2s_final(&a, x); P_blake2s_final(&b, y); n13++;
		if (memcmp(x, y, 40) || memcmp(&a, &b, sizeof a)) b13++;
	}
	printf("blake2s_final: %ld cases, every outlen 0..32, %ld differ\n", n13, b13);
	for (long it = 0; it < 400000; it++) { u8 s[32], p[32], x[32], y[32]; fill(s, 32); fill(p, 32);
		U_curve25519_generic(x, s, p); P_curve25519_generic(y, s, p); n21++; if (memcmp(x, y, 32)) b21++; }
	printf("curve25519_generic: %ld cases, %ld differ\n", n21, b21);
	return b13 || b21;
}
