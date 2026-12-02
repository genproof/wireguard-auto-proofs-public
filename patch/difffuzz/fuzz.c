/* fuzz.c: both sides in one process, compared after every op */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
size_t U_run(const uint8_t *, size_t, uint64_t *, size_t, int *);
size_t P_run(const uint8_t *, size_t, uint64_t *, size_t, int *);
#define CAP 8192
static uint64_t ta[CAP], tb[CAP];
static int oa[CAP];
int LLVMFuzzerTestOneInput(const uint8_t *d, size_t n)
{
	if (n > 6000) return 0;
	size_t a = U_run(d, n, ta, CAP, oa), b = P_run(d, n, tb, CAP, NULL);
	if (a != b || memcmp(ta, tb, a * 8)) {
		size_t i;
		for (i = 0; i < a && i < b && ta[i] == tb[i]; i++);
		fprintf(stderr, "DIFFERENCE at step %zu of %zu/%zu, opcode %d (0x%x)\n", i, a, b, oa[i], oa[i]);
		abort();
	}
	return 0;
}
#ifdef STANDALONE
#include <dirent.h>
int main(int argc, char **argv)
{
	/* replay files or a directory, without libFuzzer */
	long files = 0;
	for (int i = 1; i < argc; i++) {
		DIR *dd = opendir(argv[i]);
		char path[4096];
		struct dirent *e;
		do {
			const char *p = argv[i];
			if (dd) { e = readdir(dd); if (!e) break; if (e->d_name[0] == '.') continue;
				snprintf(path, sizeof(path), "%s/%s", argv[i], e->d_name); p = path; }
			FILE *f = fopen(p, "rb");
			if (!f) continue;
			static uint8_t buf[1 << 16];
			size_t n = fread(buf, 1, sizeof(buf), f);
			fclose(f);
			LLVMFuzzerTestOneInput(buf, n);
			files++;
		} while (dd);
		if (dd) closedir(dd);
	}
	printf("replayed %ld inputs, no difference\n", files);
	return 0;
}
#endif
