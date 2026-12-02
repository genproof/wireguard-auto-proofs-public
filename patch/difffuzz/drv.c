/* drv.c: one side of the differential harness.  Built per tree (upstream / patched); the two sides are linked into
 * one process with all their symbols localised except SIDE_run.  The script is interpreted identically on both
 * sides; after every op the whole observable state is folded into a hash, and the hash after each op goes into the
 * trace array.  See fuzz.c. */
#include "quickproof_kernel.h"
#include "quickproof_net.h"
#include <crypto/utils.h>
#include <crypto/blake2s.h>
#include <crypto/chacha.h>
#include <crypto/chacha20poly1305.h>
#include <crypto/curve25519.h>
#include <crypto/poly1305.h>
#include "noise.h"
#include "cookie.h"
#include "messages.h"
#include "peer.h"
#include "device.h"
#include "peerlookup.h"
#include "quickproof.h"
#include "drv.h"
#ifdef KSIDE
#define kvfree free
#endif

void *memcpy(void *, const void *, size_t);
void *malloc(size_t);
void abort(void);
void free(void *);
extern u64 wg_shim_boottime_ns;
extern s64 wg_shim_real_sec;
extern long wg_shim_real_nsec;
extern bool wg_shim_ratelimit_allow;
extern unsigned long wg_shim_warnings;
void wg_shim_warn_reset(void);
#ifdef KSIDE
extern unsigned long drv_kside_dummy;
#endif

void drv_kdf(u8 *, u8 *, u8 *, const u8 *, size_t, size_t, size_t, size_t, const u8 *);
void drv_hmac(u8 *, const u8 *, const u8 *, size_t, size_t);
void drv_tai64n_now(u8 *);
void drv_noise_reset(void);
bool wg_counter_validate(struct noise_replay_counter *, u64);
size_t wg_validate_header_len(u32, size_t);

/* ---- PRNG (the environment's draws) ---- */
static u64 rs;
static u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
uint8_t nondet_u8(void) { return (uint8_t)rnd(); }
uint32_t nondet_u32(void)
{
	switch (rnd() % 8) {
	case 0: return (uint32_t)(rnd() % 3);       /* collisions: the insert loop retries */
	default: return (uint32_t)rnd();
	}
}
size_t nondet_size(void) { return rnd() % 64; }
void nondet_bytes(uint8_t *b, size_t n)
{
	/* zero bytes are the shim's barrier: no draw, or the side on the kernel's text (k1), with no barrier in memneq.c, would
	 * see another stream.  env.c does draw here; nothing depends on the value */
	if (!n)
		return;
	unsigned k = rnd() % 32;
	for (size_t i = 0; i < n; i++)
		b[i] = k == 0 ? 0 : k == 1 ? 0xff : (uint8_t)rnd();
}

/* ---- trace ---- */
static u64 H;
static void t_bytes(const void *p, size_t n)
{
	const u8 *b = p;
	u64 h = H;
	for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 0x100000001b3ULL; }
	H = h;
}
#ifdef DRV_TRACE   /* debugging: every observation on stderr, by side */
#include <stdio.h>
#define STR2(x) #x
#define STR(x) STR2(x)
static void t_u64(u64 v) { fprintf(stderr, STR(SIDE_RUN) " %d %llx\n", __LINE__, (unsigned long long)v); t_bytes(&v, 8); }
#define t_bytes(p, n) (fprintf(stderr, STR(SIDE_RUN) " %d b%zu\n", __LINE__, (size_t)(n)), t_bytes(p, n), fprintf(stderr, STR(SIDE_RUN) " %d %llx\n", __LINE__, (unsigned long long)H))
#else
static void t_u64(u64 v) { t_bytes(&v, 8); }
#endif

/* the hooks of the instrumented shim: every memzero_explicit (size, order), every allocation and free */
void drv_memzero_hook(void *s, size_t n)
{
	(void)s;
	t_u64(0x7a00000000ULL + (n == sizeof(struct wg_peer) ? 0 : n));   /* the two sides' peers differ in size */
}
#define NALLOC 512
static void *alloc_ptr[NALLOC]; static unsigned nalloc;
static bool fail_next_alloc;          /* the next allocation fails */
static struct wg_peer *dying;         /* removed from the tables, freed by its last put */
static bool dying_freed;
void *drv_calloc(size_t a, size_t b)
{
	void *p;
	if (fail_next_alloc) {
		fail_next_alloc = false;
		t_u64(0xfa11000000ULL + a * b);
		return NULL;
	}
	p = calloc(a, b);
	t_u64(0xa110c00000ULL + a * b);
	if (p && nalloc < NALLOC) alloc_ptr[nalloc++] = p;
	return p;
}
void drv_free(void *p)
{
	unsigned i, id = 0xffff;
	for (i = 0; i < nalloc; i++) if (alloc_ptr[i] == p) { id = i; alloc_ptr[i] = NULL; break; }
	if (p && p == dying) dying_freed = true;
	t_u64(0xf4ee000000ULL + id);
	free(p);
}

/* ---- the world ---- */
#define NDEV 2
#define NPEER 2
struct dev {
	struct wg_device wg;
#ifdef KSIDE
	struct index_hashtable *it;
	struct pubkey_hashtable *pt;
#else
	struct index_hashtable it;
	struct pubkey_hashtable pt;
#endif
	struct wg_peer *p[NPEER];
};
static struct dev D[NDEV];
static struct noise_keypair *held[8];
static struct wg_peer *heldp[8];
static struct noise_replay_counter ctr[2];
#define NMSG 3
static struct message_handshake_initiation mi[NMSG];
static struct message_handshake_response mr[NMSG];
static struct message_handshake_cookie mc[NMSG];
static struct blake2s_ctx bctx[2];
static struct poly1305_desc_ctx pd[2];
static struct chacha_state cs[2];
#define BUFSZ 1400
static u8 inb[BUFSZ], outb[BUFSZ + 64], ctb[BUFSZ + 64];
static const u8 *sp, *se;
static u8 g8(void) { return sp < se ? *sp++ : 0; }
static u32 g16(void) { u32 a = g8(); return a | (u32)g8() << 8; }
static u64 g64(void) { u64 v = 0; for (int i = 0; i < 8; i++) v |= (u64)g8() << (8 * i); return v; }

/* fault injection in noise.c's calls of curve25519 */
static int fault_cnt, fault_kind, fault_state;
static struct wg_peer *fault_peer;
static int fault_tick(void)
{
	if (fault_cnt > 0 && --fault_cnt == 0) {
		if (fault_kind == 0)
			return 1;
		fault_peer->handshake.state = fault_state;
	}
	return 0;
}
bool drv_curve25519(u8 *o, const u8 *s, const u8 *b)
{
	bool r = curve25519(o, s, b);
	return fault_tick() ? false : r;
}
bool drv_curve25519_generate_public(u8 *o, const u8 *s)
{
	bool r = curve25519_generate_public(o, s);
	return fault_tick() ? false : r;
}

static int peer_id(const struct wg_peer *p)
{
	if (!p) return 0;
	for (int d = 0; d < NDEV; d++)
		for (int i = 0; i < NPEER; i++)
			if (p == D[d].p[i]) return 1 + d * NPEER + i;
	return 0xff;
}
#ifdef KSIDE
#define E_HASHED(e) (!hlist_unhashed(&(e)->index_hash))
#else
#define E_HASHED(e) ((e)->hashed)
#endif
static void t_entry(const struct index_hashtable_entry *e)
{
	t_u64(peer_id(e->peer));
	t_u64(E_HASHED(e));
	t_u64(e->type);
	if (E_HASHED(e)) t_u64(e->index);
}
static void t_key(const struct noise_symmetric_key *k)
{
	t_bytes(k->key, sizeof(k->key));
	t_u64(k->birthdate);
	t_u64(k->is_valid);
}
static void t_kp(const struct noise_keypair *k)
{
	if (!k) { t_u64(0xdead); return; }
	t_entry(&k->entry);
	t_key(&k->sending);
	t_u64(k->sending_counter.counter);
	t_key(&k->receiving);
	t_u64(k->receiving_counter.counter);
	t_bytes(k->receiving_counter.backtrack, sizeof(k->receiving_counter.backtrack));
	t_u64(k->remote_index);
	t_u64(k->i_am_the_initiator);
	t_u64(k->refcount.refcount);
	t_u64(k->internal_id);
}
static void t_peer(const struct wg_peer *p)
{
	const struct noise_handshake *h = &p->handshake;
	const struct cookie *c = &p->latest_cookie;
	t_u64(p->is_dead);
	t_u64(p->refcount.refcount);
	t_u64(p->last_sent_handshake.counter);
	t_entry(&h->entry);
	t_u64(h->state);
	t_u64(h->last_initiation_consumption);
	t_bytes(h->ephemeral_private, 32);
	t_bytes(h->remote_static, 32);
	t_bytes(h->remote_ephemeral, 32);
	t_bytes(h->precomputed_static_static, 32);
	t_bytes(h->preshared_key, 32);
	t_bytes(h->hash, 32);
	t_bytes(h->chaining_key, 32);
	t_bytes(h->latest_timestamp, 12);
	t_u64(h->remote_index);
	t_u64(c->birthdate);
	t_u64(c->is_valid);
	t_bytes(c->cookie, 16);
	t_u64(c->have_sent_mac1);
	t_bytes(c->last_mac1_sent, 16);
	t_bytes(c->cookie_decryption_key, 32);
	t_bytes(c->message_mac1_key, 32);
	t_kp(p->keypairs.current_keypair);
	t_kp(p->keypairs.previous_keypair);
	t_kp(p->keypairs.next_keypair);
}
static void t_world(void)
{
	for (int d = 0; d < NDEV; d++) {
		struct wg_device *w = &D[d].wg;
		t_bytes(w->static_identity.static_public, 32);
		t_bytes(w->static_identity.static_private, 32);
		t_u64(w->static_identity.has_identity);
		t_bytes(w->cookie_checker.secret, 32);
		t_u64(w->cookie_checker.secret_birthdate);
		t_bytes(w->cookie_checker.cookie_encryption_key, 32);
		t_bytes(w->cookie_checker.message_mac1_key, 32);
		for (int i = 0; i < NPEER; i++)
			if (D[d].p[i]) t_peer(D[d].p[i]);
#ifndef NO_SHIM_STATE
		for (struct index_hashtable_entry *e = D[d].it.head; e; e = e->next) {  /* table order */
			t_u64(e->index);
			t_u64(e->type);
		}
		t_u64(0x7ab1e);
#endif
	}
	for (int i = 0; i < 8; i++)
		if (held[i]) t_kp(held[i]);
	t_bytes(ctr, sizeof(ctr));
	t_u64(wg_shim_warnings);
#ifndef NO_SHIM_STATE
	t_bytes(wg_shim_refcount_warn, sizeof(wg_shim_refcount_warn));
#endif
	t_bytes(mi, sizeof(mi));
	t_bytes(mr, sizeof(mr));
	t_bytes(mc, sizeof(mc));
	t_bytes(bctx, sizeof(bctx));
	t_bytes(cs, sizeof(cs));
	for (int i = 0; i < 2; i++) {
#ifdef DUMP_PAD
		t_bytes(&pd[i], sizeof(pd[i]));
#else
		t_bytes(pd[i].buf, sizeof(pd[i].buf));
		t_u64(pd[i].buflen);
		t_bytes(pd[i].s, sizeof(pd[i].s));
		t_bytes(&pd[i].state, sizeof(pd[i].state));
#endif
	}
}

static const u8 low_order[8][32] = {
	{ 0 },
	{ 1 },
	{ 0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae, 0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a,
	  0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd, 0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00 },
	{ 0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24, 0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef, 0x5b,
	  0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86, 0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f, 0x11, 0x57 },
	{ 0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
	  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f },
	{ 0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
	  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f },
	{ 0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
	  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f },
	{ 0xda, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
	  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff },
};

static void pick_key(u8 k[32])
{
	u8 c = g8();
	switch (c & 7) {
	case 0: memset(k, 0, 32); break;
	case 1: memset(k, 0xff, 32); break;
	case 2: memcpy(k, low_order[(c >> 3) & 7], 32); break;
	default:
		for (int i = 0; i < 32; i++)
			k[i] = (u8)(rs >> (8 * (i & 7))) ^ (u8)(c + i * 37);
		rnd();
	}
}

static void table_remove(struct wg_peer *p)
{
#ifdef KSIDE
	wg_pubkey_hashtable_remove(p->device->peer_hashtable, p);
#else
	struct wg_peer **l = &p->device->peer_hashtable->head;
	while (*l && *l != p) l = &(*l)->pubkey_next;
	if (*l) *l = p->pubkey_next;
#endif
}

static void put_peer_ret(struct wg_peer *r)
{
	u8 keep = g8();
	t_u64(peer_id(r));
	if (!r)
		return;
	if (keep & 1) {  /* keep the reference for later, or put at once: the driver's references are dropped by op 20 */
		for (int i = 0; i < 8; i++)
			if (!heldp[i]) { heldp[i] = r; return; }
	}
	wg_peer_put(r);
}

static struct wg_peer *first_peer(void)
{
	for (int d = 0; d < NDEV; d++)
		for (int i = 0; i < NPEER; i++)
			if (D[d].p[i]) return D[d].p[i];
	return NULL;
}

/* restore what a lookup at 0 references cleared (the same on both sides, recorded) */
static void fix_entries(void)
{
	for (int d = 0; d < NDEV; d++)
		for (int i = 0; i < NPEER; i++) {
			struct wg_peer *p = D[d].p[i];
			if (!p) continue;
			struct noise_keypair *k[3] = { p->keypairs.current_keypair, p->keypairs.previous_keypair,
						       p->keypairs.next_keypair };
			if (!p->handshake.entry.peer) {
				t_u64(0x0e11);
				p->handshake.entry.peer = p;
			}
			for (int j = 0; j < 3; j++)
				if (k[j] && !k[j]->entry.peer) {
					t_u64(0x0e12);
					k[j]->entry.peer = p;
				}
		}
	for (int i = 0; i < 8; i++)
		if (held[i] && !held[i]->entry.peer) {
			held[i]->entry.peer = first_peer();
			if (!held[i]->entry.peer)
				held[i] = NULL;    /* no peer is left to take it out of a table */
		}
}

/* the peer the script names, or the first one alive; NULL only when every peer is gone */
static struct wg_peer *pick_peer(void)
{
	u8 c = g8();
	struct wg_peer *p = D[(c >> 1) & 1].p[c & 1];
	return p ? p : first_peer();
}

/* the last put of a peer, as peer.c's wg_peer_remove: gone from the public-key table, keypairs and handshake cleared.  Held
 * keypairs of the peer are dropped first, as nothing in the kernel holds one past this point */
static void forget_released(void)
{
	if (!dying_freed)
		return;
	dying_freed = false;
	for (int i = 0; i < 8; i++)
		if (heldp[i] == dying) heldp[i] = NULL;
	dying = NULL;
}
static struct noise_keypair *pick_kp(struct wg_peer *p, u8 c)
{
	switch (c & 3) {
	case 0: return p->keypairs.current_keypair;
	case 1: return p->keypairs.previous_keypair;
	case 2: return p->keypairs.next_keypair;
	default: return held[(c >> 2) & 7];
	}
}

/* the mutation of a message before it is consumed; all in place, recorded through the world dump */
static void mutate(u8 *m, size_t len, size_t eph_off)
{
	u8 c = g8();
	switch (c & 7) {
	case 0: case 1: case 2: break;                   /* as it is */
	case 3: m[g16() % len] ^= (u8)(1u << (c >> 5)); break;
	case 4: memcpy(m + eph_off, low_order[(c >> 3) & 7], 32); break;
	case 5: { u32 at = g16() % len; m[at] = g8(); break; }
	case 6: m[len - 1 - g8() % 32] ^= 1; break;      /* the macs */
	default: if (eph_off > 8) m[eph_off + 32 + g8() % (len - eph_off - 32)] ^= 1; break;
	}
}

static void mk_skb(struct sk_buff *s, u8 *data, unsigned len)
{
	u8 c = g8();
	memset(s, 0, sizeof(*s));
	s->data = data;
	s->len = len;
	s->protocol = (c & 3) == 0 ? htons(ETH_P_IP) : (c & 3) == 1 ? htons(ETH_P_IPV6) : (c & 3) == 2 ? 0 : 0x1234;
	for (int i = 0; i < 4; i++) ((u8 *)&s->ip4.saddr)[i] = (u8)(c >> 4) + i;
	for (int i = 0; i < 16; i++) ((u8 *)&s->ip6.saddr)[i] = (u8)(c >> 3) + i;
	((u8 *)&s->udp.source)[0] = c;
	((u8 *)&s->udp.source)[1] = 0x51;
}

static void msg_ref(u8 c, u8 **m, unsigned *len)
{
	int s = (c >> 1) % NMSG;
	if (c & 1) { *m = (u8 *)&mr[s]; *len = sizeof(mr[s]); }
	else { *m = (u8 *)&mi[s]; *len = sizeof(mi[s]); }
}

static int rounds(u8 c) { return (c & 3) == 3 ? 8 : (c & 1) ? 20 : 12; }

/* an exact-size heap copy of the input, so that any over-read hits a redzone */
static u8 *xin(const u8 *src, size_t n)
{
	u8 *e = malloc(n ? n : 1);
	if (n) memcpy(e, src, n);
	return e;
}

static void op_crypto(u8 op)
{
	switch (op) {
	case 0: {   /* blake2s init */
		int s = g8() & 1; u32 outlen = g8() % 33;
		memset(&bctx[s], 0xcc, sizeof(bctx[s]));
		blake2s_init(&bctx[s], outlen);
		break;
	}
	case 1: {
		int s = g8() & 1; u32 outlen = 1 + g8() % 32, keylen = 1 + g8() % 32; u8 key[32];
		pick_key(key);
		memset(&bctx[s], 0xcc, sizeof(bctx[s]));
		blake2s_init_key(&bctx[s], outlen, key, keylen);
		break;
	}
	case 2: {
		int s = g8() & 1; u32 n = g16() % (BUFSZ - 8), o = g8() & 7;
		u8 *e = xin(inb + o, n);
		blake2s_update(&bctx[s], e, n);
		free(e);
		break;
	}
	case 3: {
		int s = g8() & 1, o = g8() & 7; u32 l = bctx[s].outlen;
		if (l > 32) break;
		memset(outb, 0xee, 80);
		blake2s_final(&bctx[s], outb + o);
		t_bytes(outb, 80);
		break;
	}
	case 4: {
		u32 n = g16() % (BUFSZ - 8), outlen = 1 + g8() % 32, keylen = g8() % 33; u8 key[32];
		pick_key(key);
		memset(outb, 0xee, 40);
		blake2s(keylen ? key : NULL, keylen, inb, n, outb, outlen);
		t_bytes(outb, 40);
		break;
	}
	case 5: {   /* poly1305 */
		int s = g8() & 1; u8 key[32];
		pick_key(key);
		memset(&pd[s], 0xcc, sizeof(pd[s]));
		poly1305_init(&pd[s], key);
		break;
	}
	case 6: {
		int s = g8() & 1; u32 n = g16() % (BUFSZ - 8), o = g8() & 7;
		if (g8() & 1) n &= 63;
		u8 *e = xin(inb + o, n);
		poly1305_update(&pd[s], e, n);
		free(e);
		break;
	}
	case 7: {
		int s = g8() & 1, o = g8() & 7;
		memset(outb, 0xee, 40);
		poly1305_final(&pd[s], outb + o);
		t_bytes(outb, 40);
		break;
	}
	case 8: {   /* chacha */
		int s = g8() & 1; u32 k[8]; u8 key[32], iv[16];
		pick_key(key);
		memcpy(k, key, 32);
		for (int i = 0; i < 16; i++) iv[i] = g8();
		if (g8() & 1) memset(iv, 0xff, 4);    /* the block counter wraps */
		chacha_init(&cs[s], k, iv);
		break;
	}
	case 9: {
		int s = g8() & 1, nr = rounds(g8()), o = g8() & 7; u32 n = g16() % (BUFSZ - 8);
		u8 m = g8();
		if (m & 1) {
			memcpy(outb, inb, BUFSZ);
			chacha_crypt(&cs[s], outb + o, outb + o, n, nr);
		} else if (m & 2) {   /* partial overlap: the result is the kernel's word size */
			memcpy(outb, inb, BUFSZ);
			chacha_crypt(&cs[s], outb + o, outb + ((o + (m >> 2)) & 7), n, nr);
		} else {
			u8 *e = xin(inb + (m >> 5), n);
			memset(outb, 0xee, BUFSZ + 8);
			chacha_crypt(&cs[s], outb + o, e, n, nr);
			free(e);
		}
		t_bytes(outb, BUFSZ + 8);
		break;
	}
	case 10: {
		int s = g8() & 1, nr = rounds(g8());
		memset(outb, 0xee, 80);
		chacha_block_generic(&cs[s], outb + 3, nr);
		t_bytes(outb, 80);
		break;
	}
	case 11: {
		int s = g8() & 1, nr = rounds(g8()); u32 o[10];
		memset(o, 0xee, sizeof(o));
		if (g8() & 1) hchacha_block(&cs[s], o + 1, nr); else hchacha_block_generic(&cs[s], o + 1, nr);
		t_bytes(o, sizeof(o));
		break;
	}
	case 12: {  /* AEAD: encrypt, decrypt, mutated decrypt, in place */
		int x = g8() & 1, inplace = g8() & 1; u32 n = g16() % 700, ad = g16() % 300; u64 nonce = g64();
		u8 key[32], xn[24]; bool ok;
		pick_key(key);
		for (int i = 0; i < 24; i++) xn[i] = g8();
		u8 *ee = xin(inb, n), *ea = xin(inb + 700, ad);
		memset(ctb, 0xee, BUFSZ + 64);
		if (inplace) memcpy(ctb, inb, n);
		if (x) xchacha20poly1305_encrypt(ctb, inplace ? ctb : ee, n, ea, ad, xn, key);
		else chacha20poly1305_encrypt(ctb, inplace ? ctb : ee, n, ea, ad, nonce, key);
		t_bytes(ctb, BUFSZ + 64);
		{
			u8 c = g8(); u32 l = n + 16;
			if (c & 1) ctb[g16() % l] ^= (u8)(1u << (c >> 5));
			if (c & 2) l = g16() % (n + 17);
			if (c & 4) ad = ad ? ad - 1 : ad;
			memset(outb, 0xee, BUFSZ + 8);
			if (c & 8) { memcpy(outb, ctb, l); }
			u8 *ec = xin(ctb, l);
			ok = x ? xchacha20poly1305_decrypt(outb, (c & 8) ? outb : ec, l, ea, ad, xn, key)
			       : chacha20poly1305_decrypt(outb, (c & 8) ? outb : ec, l, ea, ad, nonce, key);
			t_u64(ok);
			t_bytes(outb, BUFSZ + 8);
			free(ec);
		}
		free(ee);
		free(ea);
		break;
	}
	case 13: {  /* X25519 */
		u8 s[32], p[32], o[34]; bool r;
		pick_key(s);
		pick_key(p);
		memset(o, 0xee, 34);
		switch (g8() & 3) {
		case 0: curve25519_generic(o + 1, s, p); break;
		case 1: r = curve25519(o + 1, s, p); t_u64(r); break;
		case 2: r = curve25519_generate_public(o + 1, s); t_u64(r); break;
		default: curve25519_generate_secret(o + 1); t_bytes(o, 34); curve25519_clamp_secret(s); t_bytes(s, 32); break;
		}
		t_bytes(o, 34);
		break;
	}
	case 14: {  /* kdf, every shape */
		u8 a[34], b[34], c[34], ck[32], m = g8(); u32 al = g8() % 33, bl = g8() % 33, cl = g8() % 33, dl = g8();
		memset(a, 0xee, 34); memset(b, 0xee, 34); memset(c, 0xee, 34);
		pick_key(ck);
		if (!(m & 8))
			dl = 0;
		drv_kdf((m & 1) ? a + 1 : NULL, (m & 2) ? b + 1 : NULL, (m & 4) ? c + 1 : NULL, inb, al, bl, cl, dl, ck);
		t_bytes(a, 34); t_bytes(b, 34); t_bytes(c, 34);
		break;
	}
	case 15: {  /* hmac, also with keys above the block size (L09) */
		u8 o[34]; u32 il = g16() % 300, kl = g8();
		memset(o, 0xee, 34);
		drv_hmac(o + 1, inb, inb + 400, il, kl);
		t_bytes(o, 34);
		break;
	}
	case 16: {  /* tai64n, all clock shapes */
		u8 o[14];
		memset(o, 0xee, 14);
		drv_tai64n_now(o + 1);
		t_bytes(o, 14);
		break;
	}
	case 17: {  /* the replay counter */
		int s = g8() & 1; u64 v; u8 c = g8();
		switch (c & 7) {
		case 0: v = g16(); break;
		case 1: v = ctr[s].counter + (u64)g16() - 0x8000; break;
		case 2: v = ctr[s].counter - 8128 + (u64)g8() - 128; break;
		case 3:   /* the limit itself, or around it */
			if (g8() & 1) { u32 d = g8() % 5; v = (u64)REJECT_AFTER_MESSAGES - 2 + d; }
			else v = (u64)REJECT_AFTER_MESSAGES - 256 + g16() % 300;
			break;
		case 4: v = g64(); break;
		case 5: v = ctr[s].counter + 8192 * (u64)(g8()) ; break;
		case 6: { unsigned long b = g8(); ctr[s].counter = (u64)REJECT_AFTER_MESSAGES - 300 + b * 2; v = ctr[s].counter; break; }
		default: v = ctr[s].counter ? ctr[s].counter - 1 : 0; break;
		}
		t_u64(wg_counter_validate(&ctr[s], v));
		break;
	}
	case 19: {  /* the scatterlist AEAD on any layout of one region: it must give what the linear function gives */
		static u8 area[3 * PAGE_SIZE];
		static struct scatterlist sg[8], sg2[4];
		static u8 lin[BUFSZ + 16];
		u8 key[32]; u64 nonce = g64();
		u32 n = g16() % (BUFSZ - 16), ad = g8(), st = g16() % PAGE_SIZE, ents = 1 + g8() % 6, tot = n + 16, pos = st, i;
		u8 c = g8();
		bool ok, chain = (ents > 3) && (c & 1);
		pick_key(key);
		memset(sg, 0, sizeof(sg));
		memset(sg2, 0, sizeof(sg2));
		for (i = 0; i < ents; i++) {
			u32 left = st + tot - pos, l = i + 1 == ents ? left : g16() % (left + 1);
			struct scatterlist *t = (chain && i >= 3) ? &sg2[i - 3] : &sg[i];
			t->page = area + (pos & ~(u32)(PAGE_SIZE - 1));
			t->offset = pos & (PAGE_SIZE - 1);
			t->length = l;
			pos += l;
			if (i + 1 == ents) t->end = true;
		}
		if (chain) sg[3].chain = sg2;
		memset(area, 0xee, sizeof(area));
		memcpy(area + st, inb, n);
		ok = chacha20poly1305_encrypt_sg_inplace(sg, n, inb + 700, ad, nonce, key);
		chacha20poly1305_encrypt(lin, inb, n, inb + 700, ad, nonce, key);
		t_u64(ok);
		t_bytes(area, sizeof(area));
		if (memcmp(area + st, lin, tot)) abort();
		if (c & 2) area[st + g16() % tot] ^= 1;
		ok = chacha20poly1305_decrypt_sg_inplace(sg, tot, inb + 700, ad, nonce, key);
		t_u64(ok);
		t_bytes(area, sizeof(area));
		break;
	}
	case 18: {  /* the data-packet length gate */
		u32 ty = g8() & 7; size_t l = g16();
		if (g8() & 1) ty |= (u32)g8() << 24;
		t_u64(wg_validate_header_len(ty, l));
		break;
	}
	}
}

static void op_proto(u8 op)
{
	switch (op) {
	case 0: {   /* clocks */
		u8 c = g8();
		switch (c & 7) {
		case 0: wg_shim_boottime_ns += g16(); break;
		case 1: wg_shim_boottime_ns += 20000000 - 2 + (g8() & 3); break;     /* the flood window */
		case 2: wg_shim_boottime_ns += (u64)(g8()) * NSEC_PER_SEC; break;    /* cookie, rekey */
		case 3: wg_shim_boottime_ns = g64() & ((1ULL << 62) - 1); break;
		case 4: wg_shim_boottime_ns = g64(); break;                          /* beyond L02: any value */
		case 5: wg_shim_real_sec += g16(); wg_shim_real_nsec = g64() % NSEC_PER_SEC; break;
		case 6: wg_shim_real_nsec = (wg_shim_real_nsec + 16777216 + g16()) % NSEC_PER_SEC; break;
		default: wg_shim_real_sec = (s64)g64(); wg_shim_real_nsec = (long)g64(); break;
		}
		break;
	}
	case 1: {
		u8 k[32]; struct dev *d = &D[g8() & 1];
		pick_key(k);
		wg_noise_set_static_identity_private_key(&d->wg.static_identity, k);
		wg_cookie_checker_precompute_device_keys(&d->wg.cookie_checker);
		break;
	}
	case 2: { struct wg_peer *p = pick_peer(); if (p) wg_noise_precompute_static_static(p); break; }
	case 3: {   /* create initiation */
		struct wg_peer *p = pick_peer(); int s = g8() % NMSG;
		if (!p) break;
		memset(&mi[s], 0xa5, sizeof(mi[s]));
		t_u64(wg_noise_handshake_create_initiation(&mi[s], &p->handshake));
		if (g8() & 1)
			wg_cookie_add_mac_to_packet(&mi[s], sizeof(mi[s]), p);
		break;
	}
	case 4: {   /* consume initiation */
		struct dev *d = &D[g8() & 1]; int s = g8() % NMSG;
		mutate((u8 *)&mi[s], sizeof(mi[s]), offsetof(struct message_handshake_initiation, unencrypted_ephemeral));
		put_peer_ret(wg_noise_handshake_consume_initiation(&mi[s], &d->wg));
		break;
	}
	case 5: {   /* create response */
		struct wg_peer *p = pick_peer(); int s = g8() % NMSG;
		if (!p) break;
		memset(&mr[s], 0xa5, sizeof(mr[s]));
		t_u64(wg_noise_handshake_create_response(&mr[s], &p->handshake));
		if (g8() & 1)
			wg_cookie_add_mac_to_packet(&mr[s], sizeof(mr[s]), p);
		break;
	}
	case 6: {   /* consume response */
		struct dev *d = &D[g8() & 1]; int s = g8() % NMSG;
		mutate((u8 *)&mr[s], sizeof(mr[s]), offsetof(struct message_handshake_response, unencrypted_ephemeral));
		put_peer_ret(wg_noise_handshake_consume_response(&mr[s], &d->wg));
		break;
	}
	case 7: {   /* begin session */
		struct wg_peer *p = pick_peer(); u8 c = g8();
		if (!p) break;
		fail_next_alloc = c & 1;
		p->is_dead = (c & 6) == 6;
		t_u64(wg_noise_handshake_begin_session(&p->handshake, &p->keypairs));
		fail_next_alloc = false;
		break;
	}
	case 8: {   /* keypair get */
		struct wg_peer *p = pick_peer(); u8 c = g8();
		if (!p) break;
		struct noise_keypair *k = wg_noise_keypair_get(pick_kp(p, c));
		t_u64(!!k);
		if (k) {
			int i;
			for (i = 0; i < 8 && held[i]; i++);
			if (i < 8) held[i] = k; else wg_noise_keypair_put(k, false);
		}
		break;
	}
	case 9: {   /* keypair put of a held reference */
		int i = g8() & 7; u8 c = g8();
		if (held[i]) { wg_noise_keypair_put(held[i], c & 1); held[i] = NULL; }
		else wg_noise_keypair_put(NULL, c & 1);
		break;
	}
	case 10: {  /* a packet arrived with this keypair */
		struct wg_peer *p = pick_peer(); u8 c = g8();
		if (!p) break;
		t_u64(wg_noise_received_with_keypair(&p->keypairs, (c & 0x80) ? NULL : pick_kp(p, c)));
		break;
	}
	case 11: { struct wg_peer *p = pick_peer(); if (p) wg_noise_expire_current_peer_keypairs(p); break; }
	case 12: { struct wg_peer *p = pick_peer(); if (p) wg_noise_handshake_clear(&p->handshake); break; }
	case 13: { struct wg_peer *p = pick_peer(); if (p) wg_noise_keypairs_clear(&p->keypairs); break; }
	case 14: {  /* arbitrary state */
		struct wg_peer *p = pick_peer(); u8 c = g8();
		if (!p) break;
		switch (c & 7) {
		case 0: p->handshake.state = (c >> 3) % 5; break;
		case 1: if (p->refcount.refcount) p->refcount.refcount += (c >> 3) % 4; break;   /* no put may free a peer in the tables */
		case 2: pick_key(p->handshake.ephemeral_private); break;
		case 3: memset(p->handshake.precomputed_static_static, 0, 32); break;
		case 4: memset(p->handshake.latest_timestamp, c >> 4, 12); break;
		case 5: p->handshake.last_initiation_consumption = g64(); break;
		case 6: p->refcount.refcount = (c & 0x80) ? 0 : 0x7fffffff; break;
#ifdef NO_KEY_CHANGE
		default: break;   /* remote_static is immutable after init: in the kernel's table the peer stays in the old bucket */
#else
		default: pick_key(p->handshake.remote_static); wg_noise_precompute_static_static(p); break;
#endif
		}
		break;
	}
	case 15: {  /* arm a fault at the n-th curve25519 of the next calls */
		u8 c = g8();
		fault_cnt = c & 7;
		fault_kind = (c >> 3) & 1;
		fault_state = (c >> 4) % 5;
		fault_peer = pick_peer();
		if (!fault_peer)
			fault_cnt = 0;
		break;
	}
	case 16: {  /* cookies */
		u8 m = g8(); u8 *b; unsigned l; struct wg_peer *p = pick_peer();
		if (!p) break;
		msg_ref(m, &b, &l);
		wg_cookie_add_mac_to_packet(b, l, p);
		break;
	}
	case 17: {
		u8 m = g8(), c = g8(); u8 *b; unsigned l; struct sk_buff skb; struct dev *d = &D[c & 1];
		msg_ref(m, &b, &l);
		mk_skb(&skb, b, l);
		wg_shim_ratelimit_allow = (c >> 1) & 1;
		t_u64(wg_cookie_validate_packet(&d->wg.cookie_checker, &skb, (c >> 2) & 1));
		break;
	}
	case 18: {
		u8 m = g8(), c = g8(); u8 *b; unsigned l; struct sk_buff skb; struct dev *d = &D[c & 1]; int s = (c >> 1) % NMSG;
		msg_ref(m, &b, &l);
		mk_skb(&skb, b, l);
		memset(&mc[s], 0xa5, sizeof(mc[s]));
		wg_cookie_message_create(&mc[s], &skb, (__le32)g64(), &d->wg.cookie_checker);
		break;
	}
	case 19: {
		u8 c = g8(); struct dev *d = &D[c & 1]; int s = (c >> 1) % NMSG;
		if (c & 0x80) mc[s].encrypted_cookie[g8() % sizeof(mc[s].encrypted_cookie)] ^= 1;
		if ((c & 0x40) && D[(c >> 3) & 1].p[(c >> 4) & 1]) mc[s].receiver_index = D[(c >> 3) & 1].p[(c >> 4) & 1]->handshake.entry.index;
		wg_cookie_message_consume(&mc[s], &d->wg);
		break;
	}
	case 20: {  /* put a held peer */
		int i = g8() & 7;
		if (heldp[i]) {
			wg_peer_put(heldp[i]);
			heldp[i] = NULL;
			forget_released();
		}
		break;
	}
	case 21: { int a = g8() & 1, b = g8() & 1; wg_cookie_checker_init(&D[a].wg.cookie_checker, &D[b].wg); break; }
	case 23: {  /* the index table directly: every mask, on handshake and keypair entries */
		struct wg_peer *p = pick_peer(), *r = NULL; u8 c = g8(), d = g8();
		if (!p) break;
		struct noise_keypair *k = pick_kp(p, c);
		u32 idx = ((d & 1) || !k) ? p->handshake.entry.index : k->entry.index;
		struct index_hashtable_entry *e;
		if (d & 2)
			idx ^= 1;
		e = wg_index_hashtable_lookup(p->device->index_hashtable, 1 + (d >> 2) % 3, idx, &r);
		t_u64(e ? e->type : 0);
		t_u64(peer_id(r));
		if (e)
			wg_peer_put(r);
		break;
	}
	case 24: {  /* the public-key table directly */
		struct wg_peer *p = pick_peer(), *r; u8 key[32], d = g8();
		if (!p) break;
		if (d & 1) memcpy(key, p->handshake.remote_static, 32); else pick_key(key);
		r = wg_pubkey_hashtable_lookup(p->device->peer_hashtable, key);
		t_u64(peer_id(r));
		wg_peer_put(r);
		break;
	}
	case 25: {  /* remove a peer, as peer.c does; its last put frees it */
		struct wg_peer *p = pick_peer();
		u8 c = g8();
		if (!p || dying)
			break;
		for (int i = 0; i < 8; i++)
			if (held[i] && held[i]->entry.peer == p) { wg_noise_keypair_put(held[i], false); held[i] = NULL; }
		p->is_dead = true;
		table_remove(p);
		wg_noise_keypairs_clear(&p->keypairs);
		if (c & 1)                         /* else the entry is still hashed, and the last put takes it out */
			wg_noise_handshake_clear(&p->handshake);
		p->refcount.refcount = 1;          /* a saturated or zeroed count from op 14 must not keep it */
		for (int i = 0; i < 8; i++)
			if (heldp[i] == p) p->refcount.refcount++;
		for (int d = 0; d < NDEV; d++)     /* gone from every operation: only what still holds it can reach it */
			for (int i = 0; i < NPEER; i++)
				if (D[d].p[i] == p) D[d].p[i] = NULL;
		if (fault_peer == p) {
			fault_peer = NULL;
			fault_cnt = 0;
		}
		dying = p;
		wg_peer_put(p);
		forget_released();
		break;
	}
	case 22: {  /* point the next response at the index of this peer's handshake or a keypair */
		struct wg_peer *p = pick_peer(); u8 c = g8(); int s = (c >> 2) % NMSG;
		if (!p) break;
		struct noise_keypair *k = pick_kp(p, c);
		mr[s].receiver_index = (c & 0x80 || !k) ? p->handshake.entry.index : k->entry.index;
		break;
	}
	}
}

static void world_init(void)
{
	memset(D, 0, sizeof(D));
	memset(held, 0, sizeof(held));
	memset(heldp, 0, sizeof(heldp));
	memset(ctr, 0, sizeof(ctr));
	memset(mi, 0, sizeof(mi)); memset(mr, 0, sizeof(mr)); memset(mc, 0, sizeof(mc));
	memset(bctx, 0, sizeof(bctx)); memset(pd, 0, sizeof(pd)); memset(cs, 0, sizeof(cs));
	for (int i = 0; i < BUFSZ; i++) inb[i] = (u8)rnd();
	wg_shim_boottime_ns = 1000000000ULL * 1000 + (rnd() & 0xffff);
	wg_shim_real_sec = 1700000000;
	wg_shim_real_nsec = 123456789;
	wg_shim_ratelimit_allow = true;
	fail_next_alloc = false;
	nalloc = 0;
	fault_cnt = 0;
#ifndef NO_SHIM_STATE
	memset(wg_shim_refcount_warn, 0, sizeof(wg_shim_refcount_warn));
#endif
	wg_shim_warnings = 0;
	wg_shim_warn_reset();
	dying = NULL;
	dying_freed = false;
	drv_noise_reset();
	wg_noise_init();
	u8 key[NDEV][32];
	int use_psk = rnd() & 1;
	for (int d = 0; d < NDEV; d++) {
		struct wg_device *w = &D[d].wg;
		for (int i = 0; i < 32; i++) key[d][i] = (u8)rnd();
#ifdef KSIDE
		D[d].it = wg_index_hashtable_alloc();
		D[d].pt = wg_pubkey_hashtable_alloc();
		w->index_hashtable = D[d].it;
		w->peer_hashtable = D[d].pt;
#else
		w->index_hashtable = &D[d].it;
		w->peer_hashtable = &D[d].pt;
#endif
		wg_noise_set_static_identity_private_key(&w->static_identity, key[d]);
		wg_cookie_checker_init(&w->cookie_checker, w);
		wg_cookie_checker_precompute_device_keys(&w->cookie_checker);
	}
	for (int d = 0; d < NDEV; d++) {
		struct wg_device *w = &D[d].wg;
		struct wg_device *o = &D[1 - d].wg;
		for (int i = 0; i < NPEER; i++) {
			struct wg_peer *p = calloc(1, sizeof(*p));
			static const u8 psk[32] = { 0x70, 0x73, 0x6b };
			D[d].p[i] = p;
			u8 pub[32];
			if (i == 0) memcpy(pub, o->static_identity.static_public, 32);
			else for (int j = 0; j < 32; j++) pub[j] = (u8)rnd();
			p->device = w;
			p->refcount.refcount = 1;
			p->internal_id = d * NPEER + i + 1;
			wg_noise_handshake_init(&p->handshake, &w->static_identity, pub, use_psk ? psk : NULL, p);
			wg_cookie_init(&p->latest_cookie);
			wg_cookie_checker_precompute_peer_keys(p);
#ifdef KSIDE
			wg_pubkey_hashtable_add(w->peer_hashtable, p);
#else
			p->pubkey_next = w->peer_hashtable->head;
			w->peer_hashtable->head = p;
#endif
		}
	}
}

static void world_fini(void)
{
	for (int i = 0; i < 8; i++) {
		if (held[i]) { wg_noise_keypair_put(held[i], false); held[i] = NULL; }
		if (heldp[i]) {
			wg_peer_put(heldp[i]);
			heldp[i] = NULL;
			forget_released();
		}
	}
	for (int d = 0; d < NDEV; d++)
		for (int i = 0; i < NPEER; i++) {
			if (!D[d].p[i]) continue;
			wg_noise_keypairs_clear(&D[d].p[i]->keypairs);
			wg_noise_handshake_clear(&D[d].p[i]->handshake);
		}
	for (int d = 0; d < NDEV; d++)
		for (int i = 0; i < NPEER; i++)
			free(D[d].p[i]);
	dying = NULL;
#ifdef KSIDE
	for (int d = 0; d < NDEV; d++) { kvfree(D[d].it); kvfree(D[d].pt); }
#endif
}

#ifndef SIDE_RUN
#error
#endif
size_t SIDE_RUN(const uint8_t *s, size_t n, u64 *trace, size_t cap, int *opcodes)
{
	size_t k = 0;
	sp = s; se = s + n;
	rs = 0x9E3779B97F4A7C15ULL ^ g64();
	if (!rs) rs = 1;
	H = 0xcbf29ce484222325ULL;
	world_init();
	t_world();
	trace[k++] = H;
	while (sp < se && k < cap - 1) {
		u8 op = g8();
		if (opcodes) opcodes[k] = op;
		if (op & 0x80)
			op_crypto((op & 0x7f) % 20);
		else
			op_proto(op % 26);
		fix_entries();
		t_world();
		trace[k++] = H;
	}
	world_fini();
	trace[k++] = H;
	return k;
}
