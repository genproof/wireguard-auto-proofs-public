// SPDX-License-Identifier: GPL-2.0
/* patch/tests/fixcheck/main.c: the triggers of P22 and P23, exactly.  poly1305_update and chacha_crypt of both trees run with
 * the arch hooks recording every call (kind, offsets, length, last argument) instead of doing the work, so lengths around 2^32
 * cost nothing: the source is a sparse mapping.  Below the trigger the calls, the buffer and buflen must be upstream's, and at
 * the trigger they must differ.
 *   P22: nbytes >= 2^32, or buflen > 0 and buflen + nbytes >= 2^32.   P23: bytes >= 2^32. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
typedef unsigned char u8;
#define BOTH(r, n, ...) r U_##n(__VA_ARGS__); r F_##n(__VA_ARGS__);
BOTH(void, poly_start, void)
BOTH(void, poly_update, const u8 *, size_t)
BOTH(unsigned int, poly_buflen, void)
BOTH(const u8 *, poly_buf, void)
BOTH(void, chacha, u8 *, const u8 *, size_t, int)

#define G (1UL << 32)
#define MAXR 16
struct rec { int what; long src, dst; unsigned long len, x; };
static struct rec R[MAXR]; static int nr; static const u8 *base;
void fix_record(int what, const void *src, const void *dst, unsigned long len, unsigned long x)
{
	if (nr < MAXR)
		R[nr] = (struct rec){ what, (const u8 *)src - base, dst ? (const u8 *)dst - base : 0, len, x };
	nr++;
}
/* the buffer of the context is not the source: normalise it */
static void norm(void) { for (int i = 0; i < nr && i < MAXR; i++) if (R[i].src < 0 || R[i].src > (long)(4 * G)) R[i].src = -1; }

static long poly(size_t pre, size_t n, int upstream, struct rec *out, int *count, unsigned *buflen, u8 *buf)
{
	void (*start)(void) = upstream ? U_poly_start : F_poly_start;
	void (*update)(const u8 *, size_t) = upstream ? U_poly_update : F_poly_update;
	start();
	update(base, pre);
	nr = 0;
	update(base + pre, n);
	norm();
	*count = nr;
	memcpy(out, R, sizeof(R));
	*buflen = upstream ? U_poly_buflen() : F_poly_buflen();
	memcpy(buf, upstream ? U_poly_buf() : F_poly_buf(), 16);
	return 0;
}
static int same_poly(size_t pre, size_t n)
{
	static struct rec a[MAXR], b[MAXR]; int ca, cb; unsigned la, lb; u8 ba[16], bb[16];
	poly(pre, n, 1, a, &ca, &la, ba);
	poly(pre, n, 0, b, &cb, &lb, bb);
	return ca == cb && la == lb && !memcmp(ba, bb, la) && !memcmp(a, b, sizeof(struct rec) * (ca < MAXR ? ca : MAXR));
}
static int same_chacha(size_t n)
{
	static struct rec a[MAXR]; int ca;
	nr = 0; U_chacha((u8 *)base + 64, base, n, 20); ca = nr; memcpy(a, R, sizeof(R));
	nr = 0; F_chacha((u8 *)base + 64, base, n, 20);
	return ca == nr && !memcmp(a, R, sizeof(struct rec) * (nr < MAXR ? nr : MAXR));
}

/* at the trigger upstream may overrun the 16-byte buffer: a crash counts as different */
static void crashed(int sig) { (void)sig; _exit(2); }
static int in_child(size_t pre, size_t n)
{
	int st;
	pid_t p = fork();
	if (!p) {
		signal(SIGSEGV, crashed);
		signal(SIGBUS, crashed);
		_exit(same_poly(pre, n));
	}
	waitpid(p, &st, 0);
	return WIFEXITED(st) && WEXITSTATUS(st) == 1;
}

int main(void)
{
	long below = 0, at = 0, bad = 0;
	base = mmap(NULL, 6 * G, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
	if (base == MAP_FAILED) { perror("mmap"); return 2; }
	/* lengths: all small ones, and around 2^31, 2^32 and 2^33 */
	static size_t ns[4000]; int nn = 0;
	for (size_t i = 0; i < 300; i++) ns[nn++] = i;
	static const size_t c[] = { 1UL << 31, G, 2 * G, 3 * G };
	for (int k = 0; k < 4; k++)
		for (long d = -70; d <= 70; d++)
			ns[nn++] = c[k] + d;
	for (size_t pre = 0; pre < 16; pre++)
		for (int i = 0; i < nn; i++) {
			size_t n = ns[i];
			int trig = n >= G || (pre && pre + n >= G);
			int s = trig ? in_child(pre, n) : same_poly(pre, n);
			if (!trig) { below++; if (!s) { printf("P22 DIFFERS below the trigger: buflen %zu, nbytes %zu\n", pre, n); bad = 1; } }
			else { at++; /* at the trigger it may coincide only where upstream's truncated length gives the same calls */
			       if (s) { printf("P22 same at the trigger: buflen %zu, nbytes %zu\n", pre, n); bad = 1; } }
		}
	printf("P22: %ld cases below the trigger, calls and buffer as upstream; %ld at it, all different\n", below, at);
	below = at = 0;
	for (int i = 0; i < nn; i++) {
		size_t n = ns[i];
		int trig = n >= G, s = same_chacha(n);
		if (!trig) { below++; if (!s) { printf("P23 DIFFERS below the trigger: bytes %zu\n", n); bad = 1; } }
		else { at++; if (s) { printf("P23 same at the trigger: bytes %zu\n", n); bad = 1; } }
	}
	printf("P23: %ld cases below the trigger, calls as upstream; %ld at it, all different\n", below, at);
	return bad;
}
