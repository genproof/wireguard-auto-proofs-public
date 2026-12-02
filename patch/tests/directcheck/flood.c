/* noise.c's flood test as gcc and CompCert type it (enum limits); printed for clock values beyond the specs' clocks */
#include "quickproof_kernel.h"
#include "noise.h"
#include "messages.h"
#include <stdio.h>

int main(void)
{
	static const u64 last[] = { 0, 1000000000ULL, 0x7fffffffffffffffULL, 0x7ffffffffecedfffULL, 0x8000000000000000ULL, 0xffffffffffffffffULL };
	static const u64 now[] = { 5, 1000000000ULL, 0x7fffffffffffffffULL, 0x8000000000000005ULL };
	for (unsigned i = 0; i < 6; i++)
		for (unsigned j = 0; j < 4; j++) {
			int flood = (s64)last[i] + NSEC_PER_SEC / INITIATIONS_PER_SECOND > (s64)now[j];
			printf("%llx %llx %d\n", (unsigned long long)last[i], (unsigned long long)now[j], flood);
		}
	return 0;
}
