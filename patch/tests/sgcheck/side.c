// SPDX-License-Identifier: GPL-2.0
/* patch/tests/sgcheck/side.c: one pseudo-random scatterlist script, the same on both sides.  K_ is the kernel's text of
 * lib/scatterlist.c and include/linux/scatterlist.h, P_ the port in patch/wg_shim.c.  Everything the API returns or
 * exposes goes into out[], addresses as offsets into the area. */
#ifdef KSIDE
#define ENT(e, p, l, o) sg_set_page(e, (struct page *)(p), l, o)
#define LAST(e) sg_mark_end(e)
#define CHAIN(a, n, b) sg_chain(a, n, b)
#define PAGE_OF(m) ((u8 *)(m)->page)
#else
#include "quickproof_kernel.h"
#define ENT(e, p, l, o) ((e)->page = (u8 *)(p), (e)->length = (l), (e)->offset = (o))
#define LAST(e) ((e)->end = true)
#define CHAIN(a, n, b) ((a)[(n) - 1].chain = (b))
#define PAGE_OF(m) ((m)->page)
#endif
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
#define NPAGES 64
#define NENT 12
static unsigned long long rs;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static unsigned long long rnd_seed_then(unsigned long long seed) { rs = seed | 1; return rnd(); }

size_t CAT(SIDE, run)(unsigned long long seed, u8 *area, unsigned long long *out)
{
	static struct scatterlist a[NENT], b[NENT];
	static struct sg_mapping_iter m;
	static u8 buf[NPAGES * 4096];
	size_t o = 0;
	int n = 1 + rnd_seed_then(seed) % 9, cut = (rnd() & 1) && n > 2 ? 1 + (int)(rnd() % (n - 1)) : 0, used = 0, ents, i;
	struct scatterlist *list = a;

	memset(a, 0, sizeof(a));
	memset(b, 0, sizeof(b));
	for (i = 0; i < n; i++) {
		unsigned int pg = rnd() % (NPAGES - 8);
		unsigned int off = rnd() % ((rnd() & 3) ? 4096 : 9000);
		unsigned int len = (rnd() & 3) == 0 ? 0 : rnd() % ((rnd() & 1) ? 300 : 12000);
		struct scatterlist *e = cut && i >= cut ? &b[i - cut] : &a[i];
		if (((off + len) >> 12) + pg + 1 >= NPAGES)
			len = 0;
		ENT(e, area + (size_t)pg * 4096, len, off);
		if (i + 1 == n)
			LAST(e);
	}
	if (cut)
		CHAIN(a, cut + 1, b);   /* a[cut] is the chain entry: entry `cut` onward are in b */
	ents = sg_nents(list);
	out[o++] = ents;
	used = (rnd() & 3) ? ents : 1 + (int)(rnd() % ents);
	{
		unsigned int fl = (rnd() & 1 ? SG_MITER_ATOMIC : SG_MITER_LOCAL) | (rnd() & 1 ? SG_MITER_TO_SG : SG_MITER_FROM_SG);
		sg_miter_start(&m, list, used, fl);
		for (i = 0; i < 60; i++) {
			int op = rnd() % 4;
			if (op == 0) {
				out[o++] = sg_miter_skip(&m, rnd() % 6000);
			} else {
				bool r = sg_miter_next(&m);
				out[o++] = r;
				if (!r)
					break;
				out[o++] = (u8 *)m.addr - area;
				out[o++] = PAGE_OF(&m) - area;
				out[o++] = m.length;
				out[o++] = m.consumed;
				if (op == 1)
					m.consumed = rnd() % (m.length + 1 + ((rnd() & 15) ? 0 : 5));   /* past the end: the warning */
			}
		}
		sg_miter_stop(&m);
		out[o++] = m.length;
		out[o++] = m.consumed;
		out[o++] = m.__offset;
		out[o++] = m.__remaining;
	}
	{
		size_t bl = rnd() % 30000, sk = (rnd() & 1) ? rnd() % 5000 : 0;
		bool to = rnd() & 1;
		for (size_t k = 0; k < bl; k++)
			buf[k] = (u8)rnd();
		out[o++] = sg_copy_buffer(list, used, buf, bl, sk, to);
		{
			unsigned long long h = 0xcbf29ce484222325ULL;
			for (size_t k = 0; k < bl; k++) { h ^= buf[k]; h *= 0x100000001b3ULL; }
			for (size_t k = 0; k < (size_t)NPAGES * 4096; k++) { h ^= area[k]; h *= 0x100000001b3ULL; }
			out[o++] = h;
		}
	}
	return o;
}
