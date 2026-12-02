// SPDX-License-Identifier: GPL-2.0
/* patch/tests/sgcheck/main.c: both sides on the same scripts, each on its own copy of the same area */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define NPAGES 64
#define OUT 4096
size_t K_run(unsigned long long, unsigned char *, unsigned long long *);
size_t P_run(unsigned long long, unsigned char *, unsigned long long *);
extern unsigned long K_warnings, P_warnings(void);
int main(int argc, char **argv)
{
	long iters = argc > 1 ? atol(argv[1]) : 300000, bad = 0, steps = 0;
	unsigned char *a = aligned_alloc(4096, NPAGES * 4096), *b = aligned_alloc(4096, NPAGES * 4096);
	static unsigned long long oa[OUT], ob[OUT];
	for (size_t i = 0; i < NPAGES * 4096; i++)
		a[i] = b[i] = (unsigned char)(i * 131 + (i >> 8));
	for (long i = 1; i <= iters; i++) {
		unsigned long long seed = i * 0x9e3779b97f4a7c15ULL;
		size_t n = K_run(seed, a, oa), m = P_run(seed, b, ob);
		steps += n;
		if (n != m || memcmp(oa, ob, n * 8) || memcmp(a, b, NPAGES * 4096) || K_warnings != P_warnings()) {
			printf("DIFFERENT at script %ld: %zu/%zu values, warnings %lu/%lu\n", i, n, m, K_warnings, P_warnings());
			for (size_t k = 0; k < n && k < m; k++)
				if (oa[k] != ob[k]) { printf("value %zu: %llx / %llx\n", k, oa[k], ob[k]); break; }
			bad = 1;
			break;
		}
	}
	printf("sgcheck: %ld scripts, %ld values, %lu warnings, %s\n", iters, steps, K_warnings, bad ? "DIFFERENT" : "kernel text and port agree");
	return bad;
}
