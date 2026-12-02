// SPDX-License-Identifier: GPL-2.0
/*
 * wg_shim.c: the kernel environment of the WireGuard handshake in plain C.  QUICKPROOF SHIM (not upstream code).
 *
 * A library unit like the code under test.  Everything here is single-threaded.
 */
#include "quickproof_kernel.h"
#include "quickproof_net.h"
#include <crypto/utils.h>
#include "peer.h"
#include "device.h"
#include "timers.h"
#include "ratelimiter.h"
#include "quickproof.h"

/* ---- QUICKPROOF clocks: inputs ---- */
u64 wg_shim_boottime_ns;          /* ktime_get_coarse_boottime_ns() */
s64 wg_shim_real_sec;             /* ktime_get_real_ts64(): tv_sec */
long wg_shim_real_nsec;           /* ktime_get_real_ts64(): tv_nsec, in [0, NSEC_PER_SEC) */

u64 ktime_get_coarse_boottime_ns(void)
{
	return wg_shim_boottime_ns;
}

void ktime_get_real_ts64(struct timespec64 *ts)
{
	ts->tv_sec = wg_shim_real_sec;
	ts->tv_nsec = wg_shim_real_nsec;
}

/* ---- QUICKPROOF randomness: any bytes (nondet_*), the last draws kept for the specs to compare with ---- */
u8 wg_shim_random_log[32];        /* the first (at most 32) bytes of the last get_random_bytes* call */
u8 wg_shim_random_log_prev[32];   /* the same for the call before */
u32 wg_shim_random_u32;           /* the last get_random_u32() */

void get_random_bytes(void *buf, size_t len)
{
	u8 *b = (u8 *)buf;
	size_t i;

	nondet_bytes(b, len);
	for (i = 0; i < 32; i++)
		wg_shim_random_log_prev[i] = wg_shim_random_log[i];
	for (i = 0; i < len && i < 32; i++)
		wg_shim_random_log[i] = b[i];
}

void get_random_bytes_wait(void *buf, size_t len)
{
	get_random_bytes(buf, len);
}

u32 get_random_u32(void)
{
	wg_shim_random_u32 = nondet_u32();
	return wg_shim_random_u32;
}

/* ---- QUICKPROOF allocation: calloc/free, counted for the specs' no-leak checks ---- */
unsigned long wg_shim_allocs;         /* successful kzalloc calls */
unsigned long wg_shim_alloc_failures; /* kzalloc calls that returned NULL */
unsigned long wg_shim_frees;          /* kfree/kfree_sensitive calls with a non-NULL pointer */

void *kzalloc(size_t size, gfp_t flags)
{
	void *p = calloc(1, size);

	(void)flags;
	if (p)
		wg_shim_allocs++;
	else
		wg_shim_alloc_failures++;
	return p;
}

void kfree(const void *p)
{
	if (p) {
		wg_shim_frees++;
		free((void *)p);
	}
}

/* mm/slab_common.c zeroes the allocation first: memzero_explicit(mem, ksize(mem)).  Both callers free a struct noise_keypair,
 * which is what kzalloc_obj allocated */
void kfree_sensitive(const void *p)
{
	if (p)
		memzero_explicit((void *)p, sizeof(struct noise_keypair));
	kfree(p);
}

/* ---- QUICKPROOF the zero page ---- */
const u8 quickproof_zero_page[64];

/* ---- QUICKPROOF crypto/utils.h: plain C ---- */
unsigned long __crypto_memneq(const void *a, const void *b, size_t size)
{
	const u8 *x = (const u8 *)a;
	const u8 *y = (const u8 *)b;
	unsigned long neq = 0;
	size_t i;

	for (i = 0; i < size; i++) {
		neq |= (unsigned long)(x[i] ^ y[i]);
		/* OPTIMIZER_HIDE_VAR(neq) of lib/crypto/memneq.c, without inline assembly: a compiler cannot drop a call of an
		 * external function, so it cannot turn the loop into an early exit */
		nondet_bytes((u8 *)x, 0);
	}
	return neq;
}

/* lib/crypto/utils.c on x86_64: words of 8, 4 and 2 bytes, each read whole before it is written, which decides the result
 * when dst overlaps a source.  Written with bytes: the kernel's casts to u64 * have no meaning for VST */
void __crypto_xor(u8 *dst, const u8 *src1, const u8 *src2, unsigned int len)
{
	u8 l[8];
	unsigned int n, i;

	for (n = 8; n > 1; n = n / 2) {
		while (len >= n) {
			for (i = 0; i < n; i++)
				l[i] = src1[i] ^ src2[i];
			for (i = 0; i < n; i++)
				dst[i] = l[i];
			dst += n;
			src1 += n;
			src2 += n;
			len -= n;
		}
	}
	if (len > 0)
		dst[0] = src1[0] ^ src2[0];
}

/* ---- QUICKPROOF WARN_ON and WARN_ON_ONCE: the kernel's log, as a count ---- */
unsigned long wg_shim_warnings;
static bool wg_shim_warned_once;

int wg_shim_warn(void)
{
	wg_shim_warnings++;
	return 1;
}

int wg_shim_warn_once(void)
{
	if (!wg_shim_warned_once) {
		wg_shim_warned_once = true;
		wg_shim_warnings++;
	}
	return 1;
}

/* ---- QUICKPROOF scatterlists: lib/scatterlist.c and include/linux/scatterlist.h at the pinned commit, with `u8 *page`
 * for struct page (kmap and nth_page are pointer arithmetic, the cache and pagefault calls do nothing here) ---- */
static struct scatterlist *sg_next(struct scatterlist *sg)
{
	if (sg->end)
		return NULL;

	sg++;
	if (unlikely(sg->chain))
		sg = sg->chain;

	return sg;
}

int sg_nents(struct scatterlist *sg)
{
	int nents;

	for (nents = 0; sg; sg = sg_next(sg))
		nents++;
	return nents;
}

static void __sg_page_iter_start(struct sg_page_iter *piter, struct scatterlist *sglist, unsigned int nents,
				 unsigned long pgoffset)
{
	piter->__pg_advance = 0;
	piter->__nents = nents;

	piter->sg = sglist;
	piter->sg_pgoffset = pgoffset;
}

static int sg_page_count(struct scatterlist *sg)
{
	return PAGE_ALIGN(sg->offset + sg->length) >> PAGE_SHIFT;
}

static bool __sg_page_iter_next(struct sg_page_iter *piter)
{
	if (!piter->__nents || !piter->sg)
		return false;

	piter->sg_pgoffset += piter->__pg_advance;
	piter->__pg_advance = 1;

	while (piter->sg_pgoffset >= sg_page_count(piter->sg)) {
		piter->sg_pgoffset -= sg_page_count(piter->sg);
		piter->sg = sg_next(piter->sg);
		piter->__nents--;
		if (!piter->__nents || !piter->sg)
			return false;
	}

	return true;
}

void sg_miter_start(struct sg_mapping_iter *miter, struct scatterlist *sgl, unsigned int nents, unsigned int flags)
{
	memset(miter, 0, sizeof(struct sg_mapping_iter));

	__sg_page_iter_start(&miter->piter, sgl, nents, 0);
	WARN_ON(!(flags & (SG_MITER_TO_SG | SG_MITER_FROM_SG)));
	miter->__flags = flags;
}

static bool sg_miter_get_next_page(struct sg_mapping_iter *miter)
{
	if (!miter->__remaining) {
		struct scatterlist *sg;

		if (!__sg_page_iter_next(&miter->piter))
			return false;

		sg = miter->piter.sg;

		miter->__offset = miter->piter.sg_pgoffset ? 0 : sg->offset;
		miter->piter.sg_pgoffset += miter->__offset >> PAGE_SHIFT;
		miter->__offset &= PAGE_SIZE - 1;
		miter->__remaining = sg->offset + sg->length -
				     (miter->piter.sg_pgoffset << PAGE_SHIFT) -
				     miter->__offset;
		miter->__remaining = min_t(unsigned long, miter->__remaining,
					   PAGE_SIZE - miter->__offset);
	}

	return true;
}

void sg_miter_stop(struct sg_mapping_iter *miter)
{
	WARN_ON(miter->consumed > miter->length);

	/* drop resources from the last iteration */
	if (miter->addr) {
		miter->__offset += miter->consumed;
		miter->__remaining -= miter->consumed;

		miter->page = NULL;
		miter->addr = NULL;
		miter->length = 0;
		miter->consumed = 0;
	}
}

bool sg_miter_skip(struct sg_mapping_iter *miter, off_t offset)
{
	sg_miter_stop(miter);

	while (offset) {
		off_t consumed;

		if (!sg_miter_get_next_page(miter))
			return false;

		consumed = min_t(off_t, offset, miter->__remaining);
		miter->__offset += consumed;
		miter->__remaining -= consumed;
		offset -= consumed;
	}

	return true;
}

bool sg_miter_next(struct sg_mapping_iter *miter)
{
	sg_miter_stop(miter);

	/*
	 * Get to the next page if necessary.
	 * __remaining, __offset is adjusted by sg_miter_stop
	 */
	if (!sg_miter_get_next_page(miter))
		return false;

	miter->page = miter->piter.sg->page + ((size_t)miter->piter.sg_pgoffset << PAGE_SHIFT);
	miter->consumed = miter->length = miter->__remaining;

	miter->addr = miter->page + miter->__offset;

	return true;
}

size_t sg_copy_buffer(struct scatterlist *sgl, unsigned int nents, void *buf, size_t buflen, off_t skip, bool to_buffer)
{
	unsigned int offset = 0;
	struct sg_mapping_iter miter;
	unsigned int sg_flags = SG_MITER_LOCAL;

	if (to_buffer)
		sg_flags |= SG_MITER_FROM_SG;
	else
		sg_flags |= SG_MITER_TO_SG;

	sg_miter_start(&miter, sgl, nents, sg_flags);

	if (!sg_miter_skip(&miter, skip))
		return 0;

	while ((offset < buflen) && sg_miter_next(&miter)) {
		unsigned int len;

		len = min(miter.length, buflen - offset);

		if (to_buffer)
			memcpy((u8 *)buf + offset, miter.addr, len);
		else
			memcpy(miter.addr, (u8 *)buf + offset, len);

		offset += len;
	}

	sg_miter_stop(&miter);

	return offset;
}

/* ---- QUICKPROOF refcount_t: include/linux/refcount.h (__refcount_add_not_zero, __refcount_add,
 * __refcount_sub_and_test with i = 1) and lib/refcount.c (refcount_warn_saturate) at the pinned commit, one thread.
 * The count is the bits of the kernel's int; `old < 0` is wg_shim_refcount_neg(old).  patch/tests/refcount_check.sh
 * runs these against the kernel's own text on every edge value. ---- */
unsigned long wg_shim_refcount_warn[5];   /* refcount_warn_saturate calls, by enum refcount_saturation_type */

/* refcount_warn_saturate: refcount_set(r, REFCOUNT_SATURATED), then the WARN_ONCE of type t (recorded) */
static void wg_shim_refcount_warn_saturate(unsigned int *r, enum refcount_saturation_type t)
{
	*r = REFCOUNT_SATURATED;
	wg_shim_refcount_warn[t]++;
}

/* the kernel's `v < 0` on an int with these bits */
static bool wg_shim_refcount_neg(unsigned int v)
{
	return v >= 0x80000000u;
}

/* refcount_inc_not_zero: no change at 0 (false); else +1, saturating at INT_MAX + 1 or from a negative count (true) */
bool wg_shim_refcount_inc_not_zero(unsigned int *r)
{
	unsigned int old = *r;

	if (old == 0)
		return false;
	*r = old + 1u;
	if (wg_shim_refcount_neg(old) || wg_shim_refcount_neg(old + 1u))
		wg_shim_refcount_warn_saturate(r, REFCOUNT_ADD_NOT_ZERO_OVF);
	return true;
}

/* refcount_inc: +1; an increment of 0 saturates (use after free), so does one at INT_MAX or of a negative count */
void wg_shim_refcount_inc(unsigned int *r)
{
	unsigned int old = *r;

	*r = old + 1u;
	if (old == 0)
		wg_shim_refcount_warn_saturate(r, REFCOUNT_ADD_UAF);
	else if (wg_shim_refcount_neg(old) || wg_shim_refcount_neg(old + 1u))
		wg_shim_refcount_warn_saturate(r, REFCOUNT_ADD_OVF);
}

/* refcount_dec_and_test: -1; true exactly when the count goes from 1 to 0; a decrement of 0 or of a negative
 * (saturated) count saturates again (underflow) and is false */
bool wg_shim_refcount_dec_and_test(unsigned int *r)
{
	unsigned int old = *r;

	*r = old - 1u;
	if (!wg_shim_refcount_neg(old) && old == 1u)
		return true;
	if (old == 0 || wg_shim_refcount_neg(old))
		wg_shim_refcount_warn_saturate(r, REFCOUNT_SUB_UAF);
	return false;
}

/* ---- QUICKPROOF peers ---- */
unsigned long wg_shim_peer_released;   /* times a peer's reference count reached 0, for the specs */

struct wg_peer *wg_peer_get_maybe_zero(struct wg_peer *peer)
{
	if (!peer || !kref_get_unless_zero(&peer->refcount))
		return NULL;
	return peer;
}

/* peer.c kref_release and rcu_release, without a grace period; the queues and the dst cache are not in this struct wg_peer */
static void wg_shim_peer_release(struct kref *refcount)
{
	struct wg_peer *peer = container_of(refcount, struct wg_peer, refcount);

	wg_shim_peer_released++;
	wg_index_hashtable_remove(peer->device->index_hashtable, &peer->handshake.entry);
	memzero_explicit(peer, sizeof(*peer));
	free(peer);
}

void wg_peer_put(struct wg_peer *peer)
{
	if (!peer)
		return;
	kref_put(&peer->refcount, wg_shim_peer_release);
}

/* ---- QUICKPROOF the public-key table: a list of peers ---- */
struct wg_peer *wg_pubkey_hashtable_lookup(struct pubkey_hashtable *table,
					   const u8 pubkey[NOISE_PUBLIC_KEY_LEN])
{
	struct wg_peer *iter_peer, *peer = NULL;

	for (iter_peer = table->head; iter_peer; iter_peer = iter_peer->pubkey_next) {
		if (!memcmp(pubkey, iter_peer->handshake.remote_static, NOISE_PUBLIC_KEY_LEN)) {
			peer = iter_peer;
			break;
		}
	}
	return wg_peer_get_maybe_zero(peer);
}

/* ---- QUICKPROOF the index table: a list of entries ---- */
void wg_index_hashtable_remove(struct index_hashtable *table,
			       struct index_hashtable_entry *entry)
{
	struct index_hashtable_entry **link;

	if (!entry->hashed)
		return;
	for (link = &table->head; *link; link = &(*link)->next) {
		if (*link == entry) {
			*link = entry->next;
			break;
		}
	}
	entry->next = NULL;
	entry->hashed = false;
}

static bool wg_shim_index_in_use(struct index_hashtable *table, __le32 index)
{
	struct index_hashtable_entry *e;

	for (e = table->head; e; e = e->next)
		if (e->index == index)
			return true;
	return false;
}

__le32 wg_index_hashtable_insert(struct index_hashtable *table,
				 struct index_hashtable_entry *entry)
{
	wg_index_hashtable_remove(table, entry);
	do {
		entry->index = (__le32)get_random_u32();
	} while (wg_shim_index_in_use(table, entry->index));
	entry->next = table->head;
	entry->hashed = true;
	table->head = entry;
	return entry->index;
}

bool wg_index_hashtable_replace(struct index_hashtable *table,
				struct index_hashtable_entry *old,
				struct index_hashtable_entry *new)
{
	struct index_hashtable_entry **link;

	if (!old->hashed)
		return false;
	new->index = old->index;
	for (link = &table->head; *link; link = &(*link)->next) {
		if (*link == old) {
			*link = new;
			break;
		}
	}
	new->next = old->next;
	new->hashed = true;
	old->next = NULL;
	old->hashed = false;
	return true;
}

struct index_hashtable_entry *
wg_index_hashtable_lookup(struct index_hashtable *table,
			  const enum index_hashtable_type type_mask,
			  const __le32 index, struct wg_peer **peer)
{
	struct index_hashtable_entry *iter_entry, *entry = NULL;

	for (iter_entry = table->head; iter_entry; iter_entry = iter_entry->next) {
		if (iter_entry->index == index) {
			if (iter_entry->type & type_mask)
				entry = iter_entry;
			break;
		}
	}
	if (entry) {
		entry->peer = wg_peer_get_maybe_zero(entry->peer);
		if (entry->peer)
			*peer = entry->peer;
		else
			entry = NULL;
	}
	return entry;
}

/* ---- QUICKPROOF the rate limiter: the answer is an input ---- */
bool wg_shim_ratelimit_allow;

bool wg_ratelimiter_allow(struct sk_buff *skb, struct net *net)
{
	(void)skb;
	(void)net;
	return wg_shim_ratelimit_allow;
}

/* ---- QUICKPROOF wg_birthdate_has_expired: upstream's body (drivers/net/wireguard/timers.c) ---- */
bool wg_birthdate_has_expired(u64 birthday_nanoseconds, u64 expiration_seconds)
{
	return (s64)(birthday_nanoseconds + expiration_seconds * NSEC_PER_SEC)
		<= (s64)ktime_get_coarse_boottime_ns();
}
