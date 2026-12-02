/* the environment of the kernel-text side: what patch/wg_shim.c provides, with the kernel's text wherever it runs outside the
 * kernel: peerlookup.c, memneq.c, utils.c are compiled as they are, with peer.c's kref_release and rcu_release.  The scatterlist
 * port is the shim's: patch/tests/sgcheck.sh compares it with the kernel's text. */
#include "quickproof_kernel.h"
#include "quickproof_net.h"
#include <crypto/utils.h>
#include "peer.h"
#include "device.h"
#include "timers.h"
#include "ratelimiter.h"
#include "quickproof.h"
u64 wg_shim_boottime_ns; s64 wg_shim_real_sec; long wg_shim_real_nsec;
u64 ktime_get_coarse_boottime_ns(void) { return wg_shim_boottime_ns; }
void ktime_get_real_ts64(struct timespec64 *ts) { ts->tv_sec = wg_shim_real_sec; ts->tv_nsec = wg_shim_real_nsec; }
void get_random_bytes(void *buf, size_t len) { nondet_bytes(buf, len); }
void get_random_bytes_wait(void *buf, size_t len) { get_random_bytes(buf, len); }
u32 get_random_u32(void) { return nondet_u32(); }
bool wg_shim_ratelimit_allow;
void *kzalloc(size_t size, gfp_t flags) { (void)flags; return calloc(1, size); }
void kfree(const void *p) { if (p) free((void *)p); }
void kfree_sensitive(const void *p) { if (p) memzero_explicit((void *)p, sizeof(struct noise_keypair)); kfree(p); }
const u8 quickproof_zero_page[64];
unsigned long wg_shim_warnings;
static bool warned_once;
int wg_shim_warn(void) { wg_shim_warnings++; return 1; }
int wg_shim_warn_once(void) { if (!warned_once) { warned_once = true; wg_shim_warnings++; } return 1; }
void wg_shim_warn_reset(void) { warned_once = false; }
#include "sg_port.inc"
struct wg_peer *wg_peer_get_maybe_zero(struct wg_peer *peer)
{
	if (!peer || !kref_get_unless_zero(&peer->refcount))
		return NULL;
	return peer;
}
static void rcu_release(struct rcu_head *rcu)
{
	struct wg_peer *peer = container_of(rcu, struct wg_peer, rcu);
	memzero_explicit(peer, sizeof(*peer));
	free(peer);
}
static void kref_release(struct kref *refcount)
{
	struct wg_peer *peer = container_of(refcount, struct wg_peer, refcount);
	wg_index_hashtable_remove(peer->device->index_hashtable, &peer->handshake.entry);
	call_rcu(&peer->rcu, rcu_release);
}
void wg_peer_put(struct wg_peer *peer)
{
	if (!peer)
		return;
	kref_put(&peer->refcount, kref_release);
}
bool wg_ratelimiter_allow(struct sk_buff *skb, struct net *net) { (void)skb; (void)net; return wg_shim_ratelimit_allow; }
bool wg_birthdate_has_expired(u64 birthday_nanoseconds, u64 expiration_seconds)
{
	return (s64)(birthday_nanoseconds + expiration_seconds * NSEC_PER_SEC) <= (s64)ktime_get_coarse_boottime_ns();
}
