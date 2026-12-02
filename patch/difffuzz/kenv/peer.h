/* struct wg_peer of the kernel-text side: the shim's fields, with the kernel's hlist_node for the public-key table */
#ifndef _WG_PEER_H
#define _WG_PEER_H
#include "device.h"
#include "noise.h"
#include "cookie.h"
struct wg_peer {
	struct wg_device *device;
	bool is_dead;
	struct noise_keypairs keypairs;
	struct noise_handshake handshake;
	atomic64_t last_sent_handshake;
	struct cookie latest_cookie;
	struct hlist_node pubkey_hash;
	struct kref refcount;
	struct rcu_head rcu;
	u64 internal_id;
};
static inline struct wg_peer *wg_peer_get(struct wg_peer *peer)
{
	kref_get(&peer->refcount);
	return peer;
}
struct wg_peer *wg_peer_get_maybe_zero(struct wg_peer *peer);
void wg_peer_put(struct wg_peer *peer);
#endif
