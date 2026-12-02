#!/usr/bin/env python3
"""mutants.py [ids]: each mutant is a wrong version of one hunk in a copy of the second tree of the lane; the harness must
see it (run through difffuzz.sh mutants).  P22 and P23 are the mutants of LANE=c2c3, which widen each fix, the rest those of
LANE=c1c2."""
import os,re,shutil,subprocess,sys,time,glob
W=os.environ['DIFFFUZZ_OUT']     # set by difffuzz.sh
N='drivers/net/wireguard/noise.c'; C='drivers/net/wireguard/cookie.c'; B='lib/crypto/blake2s.c'; CB='lib/crypto/chacha-block-generic.c'
A='lib/crypto/chacha20poly1305.c'; P='lib/crypto/poly1305.c'; IP='include/crypto/internal/poly1305.h'; F='lib/crypto/curve25519-fiat32.c'; CV='patch/counter_validate.c'; S='patch/wg_shim.c'; MS='drivers/net/wireguard/messages.h'; CH='lib/crypto/chacha.c'
M=[
('P01a',N,'if (third_dst && third_len) {','if (third_dst) {'),
('P01b',N,'if (second_dst && second_len) {','if (second_len) {'),
('P02a',N,'put_unaligned_be32(now.tv_nsec, output + sizeof(__be64));','put_unaligned_le32(now.tv_nsec, output + sizeof(__be64));'),
('P02b',N,'put_unaligned_be64(0x400000000000000aULL + now.tv_sec, output);','put_unaligned_be64(0x400000000000000bULL + now.tv_sec, output);'),
('P03a',N,'''	if (!mix_dh(handshake->chaining_key, key, handshake->ephemeral_private,
		    handshake->remote_static))
		break;''','''	(void)mix_dh(handshake->chaining_key, key, handshake->ephemeral_private,
		    handshake->remote_static);'''),
('P03b',N,'''	if (!mix_precomputed_dh(handshake->chaining_key, key,
				handshake->precomputed_static_static))
		break;''','''	(void)mix_precomputed_dh(handshake->chaining_key, key,
				handshake->precomputed_static_static);'''),
('P04a',N,'	if (replay_attack || flood_attack)\n		break;','	if (replay_attack)\n		break;'),
('P04b',N,'	if (replay_attack || flood_attack)\n		break;','	if (flood_attack)\n		break;'),
('P04c',N,'''	if (!mix_precomputed_dh(chaining_key, key,
				handshake->precomputed_static_static))
	    break;''','''	(void)mix_precomputed_dh(chaining_key, key,
				handshake->precomputed_static_static);'''),
('P05a',N,'	if (handshake->state != HANDSHAKE_CONSUMED_INITIATION)\n		break;\n',''),
('P05b',N,'''	if (!mix_dh(handshake->chaining_key, NULL, handshake->ephemeral_private,
		    handshake->remote_static))
		break;''','''	(void)mix_dh(handshake->chaining_key, NULL, handshake->ephemeral_private,
		    handshake->remote_static);'''),
('P06a',N,'	if (!quickproof_success)\n		wg_peer_put(peer);\n',''),
('P06b',N,'	quickproof_success = true;\n',''),
('P06c',N,'	if (handshake->state != state) {\n		up_write(&handshake->lock);\n		break;\n	}\n',''),
('P06d',N,'''	if (!mix_dh(chaining_key, NULL, wg->static_identity.static_private, e))
		break;''','''	(void)mix_dh(chaining_key, NULL, wg->static_identity.static_private, e);'''),
('P07a',N,'	    handshake->state != HANDSHAKE_CONSUMED_RESPONSE)\n		break;','	    handshake->state != HANDSHAKE_CONSUMED_RESPONSE && 0)\n		break;'),
('P08a',C,'	if (!check_cookie)\n		break;\n',''),
('P08b',C,'	if (!wg_ratelimiter_allow(skb, dev_net(checker->device->dev)))\n		break;\n',''),
('P09a',C,'	if (unlikely(!peer->latest_cookie.have_sent_mac1)) {','	if (0) {'),
('P10a',CV,'their_counter >= REJECT_AFTER_MESSAGES))','their_counter > REJECT_AFTER_MESSAGES))'),
('P10b',CV,'''	if (unlikely((COUNTER_WINDOW_SIZE + their_counter) <
		     counter->counter))
		break;
''',''),
('P11a',B,'m[i] = get_unaligned_le32(data + 4 * i);','m[i] = get_unaligned_le32(data + 4 * (i ^ 1));'),
('P12a',B,'for (i = 0; i < 8; ++i)\n			v[i] = ctx->h[i];','for (i = 0; i < 8; ++i)\n			v[i] = ctx->h[i ^ 1];'),
('P13a',B,'out[i] = (u8)(ctx->h[i / 4] >> (8 * (i % 4)));','out[i] = (u8)(ctx->h[i / 4] >> (8 * (3 - i % 4)));'),
('P13b',B,'for (i = 0; i < ctx->outlen; ++i)\n		out[i]','for (i = 0; i + 1 < ctx->outlen; ++i)\n		out[i]'),
('P14a',CB,'''	/* QUICKPROOF P14: the struct copy `permuted_state = *state` word by word (VST has no struct assignment) */
	for (i = 0; i < CHACHA_STATE_WORDS; i++)
		permuted_state.x[i] = state->x[i];''','''	for (i = 0; i < CHACHA_STATE_WORDS; i++)
		permuted_state.x[i] = state->x[i ^ 1];'''),
('P15a',CB,'out[4 + i] = permuted_state.x[12 + i];','out[4 + i] = permuted_state.x[8 + i];'),
('P16a',A,'put_unaligned_le64(0, iv);\n	put_unaligned_le64(nonce, iv + 8);\n\n	chacha_init(&chacha_state, k, iv);\n	__chacha20poly1305_encrypt','put_unaligned_le64(nonce, iv);\n	put_unaligned_le64(0, iv + 8);\n\n	chacha_init(&chacha_state, k, iv);\n	__chacha20poly1305_encrypt'),
('P16b',A,'put_unaligned_le64(0, iv);\n	put_unaligned_le64(nonce, iv + 8);\n\n	chacha_init(&chacha_state, k, iv);\n	ret','put_unaligned_le64(1, iv);\n	put_unaligned_le64(nonce, iv + 8);\n\n	chacha_init(&chacha_state, k, iv);\n	ret'),
('P17a',A,'put_unaligned_le64(src_len, b.block0 + 8);','put_unaligned_le64(ad_len, b.block0 + 8);'),
('P17b',A,'put_unaligned_le64(dst_len, b.block0 + 8);','put_unaligned_le64(dst_len + 1, b.block0 + 8);'),
('P17c',A,'ret = crypto_memneq(b.block0, src + dst_len, POLY1305_DIGEST_SIZE);','ret = crypto_memneq(b.block0, src + dst_len, POLY1305_DIGEST_SIZE - 1);'),
('P19a',P,'memset(desc, 0, sizeof(*desc)); /* QUICKPROOF P19','memset(desc, 0, 16); /* QUICKPROOF P19'),
('P20a',IP,'memset(state, 0, sizeof(*state)); /* QUICKPROOF P20','memset(state, 0, 16); /* QUICKPROOF P20'),
('P21a',F,'''static __always_inline void fe_copy_lt(fe_loose *h, const fe *f)
{
	int i; /* QUICKPROOF P21: memmove of the 10 limbs, limb by limb (VST: typed memory) */

	for (i = 0; i < 10; i++)''','''static __always_inline void fe_copy_lt(fe_loose *h, const fe *f)
{
	int i; /* QUICKPROOF P21: memmove of the 10 limbs, limb by limb (VST: typed memory) */

	for (i = 0; i < 9; i++)'''),
# P21b changes nothing: v[0] is set right after the loop.  It is kept to show that a survivor can be an equivalent mutant
('P21b',F,'''	for (i = 0; i < 10; i++)
		h->v[i] = 0;
	h->v[0] = 1;''','''	for (i = 1; i < 10; i++)
		h->v[i] = 0;
	h->v[0] = 1;'''),
('P21c',F,'''static __always_inline void fe_0(fe *h)
{
	int i; /* QUICKPROOF P21: memset of the 10 limbs, limb by limb (VST: typed memory) */

	for (i = 0; i < 10; i++)''','''static __always_inline void fe_0(fe *h)
{
	int i; /* QUICKPROOF P21: memset of the 10 limbs, limb by limb (VST: typed memory) */

	for (i = 0; i < 9; i++)'''),
('P21d',F,'''	for (i = 0; i < 10; i++)
		h->v[i] = 0;
	h->v[0] = 1;''','''	for (i = 0; i < 10; i++)
		h->v[i] = 0;
	h->v[1] = 1;'''),
('Z01',N,'	memzero_explicit(key, NOISE_SYMMETRIC_KEY_LEN);\n	memzero_explicit(hash, NOISE_HASH_LEN);\n	memzero_explicit(chaining_key, NOISE_HASH_LEN);\n	up_read(&wg->static_identity.lock);\n	if (!ret_peer)','	memzero_explicit(hash, NOISE_HASH_LEN);\n	memzero_explicit(chaining_key, NOISE_HASH_LEN);\n	up_read(&wg->static_identity.lock);\n	if (!ret_peer)'),
('Z02',A,'	chacha_zeroize_state(chacha_state);\n	memzero_explicit(&b, sizeof(b));\n}\n\nvoid chacha20poly1305_encrypt','	chacha_zeroize_state(chacha_state);\n}\n\nvoid chacha20poly1305_encrypt'),
('Z03',CB,'		out[4 + i] = permuted_state.x[12 + i];\n	}\n\n	chacha_zeroize_state(&permuted_state);\n}','		out[4 + i] = permuted_state.x[12 + i];\n	}\n}'),
('Z04',F,'	memzero_explicit(&e, sizeof(e));','	memzero_explicit(&e, 8);'),
('index-a',S,'	entry->next = table->head;\n	entry->hashed = true;\n	table->head = entry;','	entry->next = NULL;\n	entry->hashed = true;\n	{ struct index_hashtable_entry **l = &table->head; while (*l) l = &(*l)->next; *l = entry; }'),
('index-b',S,'		if (iter_entry->index == index) {\n			if (iter_entry->type & type_mask)','		if (iter_entry->index == index) {\n			if (1)'),
('pubkey-a',S,'	return wg_peer_get_maybe_zero(peer);\n}\n\n/* ---- QUICKPROOF the index table','	return peer;\n}\n\n/* ---- QUICKPROOF the index table'),
('P22a',P,'if (nbytes >= POLY1305_BLOCK_SIZE - desc->buflen) {','if (nbytes > POLY1305_BLOCK_SIZE - desc->buflen) {'),
('P22b',P,'			src += bulk_len;\n			nbytes -= bulk_len;','			src += bulk_len;\n			nbytes -= bulk_len + 1;'),
('P22c',P,'		while (nbytes >= POLY1305_BLOCK_SIZE) {','		while (nbytes > POLY1305_BLOCK_SIZE) {'),
('P22d',P,'round_down(min(nbytes, 50),\n							   POLY1305_BLOCK_SIZE);','round_down(min(nbytes, 50),\n							   8);','small2'),
('P23a',CH,'	while (bytes > UINT_MAX) {','	while (bytes > 127U) {'),
('P23b',CH,'round_down(127U, CHACHA_BLOCK_SIZE);','round_down(127U, 32);','small1'),
('P23c',CH,'		bytes -= l;\n','		bytes -= l - 1;\n','small1'),
('xor-a',S,'				l[i] = src1[i] ^ src2[i];\n			for (i = 0; i < n; i++)\n				dst[i] = l[i];','				dst[i] = src1[i] ^ src2[i];'),
('alloc-b',S,'	if (p)\n		memzero_explicit((void *)p, sizeof(struct noise_keypair));\n	kfree(p);','	kfree(p);'),
('peer-a',S,'	wg_index_hashtable_remove(peer->device->index_hashtable, &peer->handshake.entry);\n	memzero_explicit(peer','	memzero_explicit(peer'),
('warn-a',S,'int wg_shim_warn(void)\n{\n	wg_shim_warnings++;\n','int wg_shim_warn(void)\n{\n'),
('sg-a',S,'		miter->__remaining = min_t(unsigned long, miter->__remaining,\n					   PAGE_SIZE - miter->__offset);\n','		miter->__remaining = min_t(unsigned long, miter->__remaining,\n					   PAGE_SIZE);\n'),
('sg-b',S,'	sg++;\n	if (unlikely(sg->chain))\n		sg = sg->chain;\n','	sg++;\n'),
('P18a',MS,'#define INITIATIONS_PER_SECOND ((unsigned long)(50))','#define INITIATIONS_PER_SECOND ((unsigned long)(49))'),
('xor-b',S,'	if (len > 0)\n		dst[0] = src1[0] ^ src2[0];\n',''),
('xor-c',S,'	for (n = 8; n > 1; n = n / 2) {','	for (n = 4; n > 1; n = n / 2) {'),
('peer-b',S,'	memzero_explicit(peer, sizeof(*peer));\n	free(peer);','	free(peer);'),
('peer-c',S,'	memzero_explicit(peer, sizeof(*peer));\n	free(peer);','	memzero_explicit(peer, sizeof(*peer));'),
('warn-b',S,'	if (!wg_shim_warned_once) {','	if (1) {'),
('sg-c',S,'		if (to_buffer)\n','		if (!to_buffer)\n'),
('P18b',MS,'#define REJECT_AFTER_MESSAGES ((unsigned long)(U64_MAX - COUNTER_WINDOW_SIZE - 1))','#define REJECT_AFTER_MESSAGES ((unsigned long)(U64_MAX - COUNTER_WINDOW_SIZE - 2))'),
('alloc-a',S,'	return calloc(1, size);\n','	return calloc(1, size + 8);\n'),
]
KF="-fno-strict-aliasing -fwrapv -fno-delete-null-pointer-checks"
SAN="-fsanitize=fuzzer-no-link,address,undefined -fno-sanitize=alignment -fno-sanitize-recover=undefined -fno-sanitize-address-globals-dead-stripping"
ids=sys.argv[1:]
slot=os.environ.get('MUT_SLOT','')     # several instances may run at once, on disjoint ids
lane=os.environ.get('LANE','c1c2')
CLB=os.path.dirname(shutil.which(os.environ.get('CLANG','clang')) or '')
ENV=dict(os.environ,ASAN_OPTIONS='detect_leaks=0:abort_on_error=1:symbolize=1',
         UBSAN_OPTIONS='print_stacktrace=1',ASAN_SYMBOLIZER_PATH=CLB+'/llvm-symbolizer')
CONTROL={'patched':'f1','small1':'sm1','small2':'sm2'}   # the unmutated build of each tree, with the same flags as a mutant's
LIM=['-timeout=20','-rss_limit_mb=4096']

def run(binary,*args):
    return subprocess.run([binary,*LIM,*args],capture_output=True,text=True,errors='replace',env=ENV)

def frame(e):
    """the first frame of the stack that is in this repository's code"""
    for l in e.splitlines():
        m=re.search(r'#\d+ 0x[0-9a-f]+ in (\S+) (\S*(?:trees|difffuzz)/\S+?)(?::\d+)*$',l.strip())
        if m: return m.group(1)+' in '+os.path.basename(m.group(2).split(':')[0])
    return 'no frame'

def verdict(e):
    """(kind, reason) of a run's stderr, or None if it found nothing.  A timeout or running out of memory says nothing about
    the mutant: undetermined, never a kill"""
    if 'ERROR: libFuzzer: timeout' in e or 'ALARM: working on' in e: return 'undetermined','timeout'
    if 'ERROR: libFuzzer: out-of-memory' in e or 'ERROR: libFuzzer: out-of-memory' in e or 'rss limit' in e: return 'undetermined','out of memory'
    m=re.search(r'DIFFERENCE at step (\d+) of (\d+)/(\d+), opcode (\d+)',e)
    if m: return 'difference','hash after op 0x%02x'%int(m.group(4))
    m=re.search(r'runtime error: ([^\n]*)',e)
    if m: return 'ubsan',re.sub(r"0x[0-9a-f]+",'ADDR',m.group(1))[:60]+' at '+frame(e)
    m=re.search(r'ERROR: AddressSanitizer: (\S+)',e)
    if m: return 'asan',m.group(1)+' at '+frame(e)
    if 'deadly signal' in e: return 'abort','abort at '+frame(e)
    return None

# the unmutated builds must replay the whole corpus clean, or no kill below means anything
needed=sorted({(m[4] if len(m)>4 else 'patched') for m in M if (not ids or m[0] in ids) and ((m[0][:3] in ('P22','P23'))==(lane=='c2c3'))})
for b in needed:
    n=CONTROL[b]
    p=run(f'{W}/out/{n}/fuzz','-runs=0',f'-artifact_prefix={W}/mutctl{slot}-',f'{W}/corpus',f'{W}/seeds')
    v=verdict(p.stderr)
    if p.returncode or v:
        sys.exit('mutants.py: the unmutated build %s does not replay clean (%s): no mutant counted'%(n,v))
    print('control %s (%s): the corpus and the seeds replay clean'%(n,b),flush=True)

tally={}; reasons={}
for mid,f,old,new,*base in M:
    if ids and mid not in ids: continue
    if (mid[:3] in ('P22','P23')) != (lane=='c2c3'): continue   # the fixes are in the lane that has them
    b=base[0] if base else 'patched'
    t=f'{W}/trees/mut{slot}'; shutil.rmtree(t,ignore_errors=True); shutil.copytree(f'{W}/trees/'+b,t)
    s=open(f'{t}/{f}').read()
    if s.count(old)!=1: print(mid,'MUTANT DOES NOT APPLY',s.count(old)); tally['not applied']=tally.get('not applied',0)+1; continue
    open(f'{t}/{f}','w').write(s.replace(old,new))
    r=subprocess.run([os.environ['DIFFFUZZ_SH'],'side-build',f'mut{slot}',f'{W}/trees/orig',t,f'-O1 {SAN} {KF} -ftrivial-auto-var-init=pattern'],capture_output=True,text=True)   # a mutant that leaves a local unset fails the same way each time
    if r.returncode: print(mid,'BUILD FAILED',r.stderr[-300:]); tally['build failed']=tally.get('build failed',0)+1; continue
    t0=time.time()
    art=f'{W}/mutart{slot}'; shutil.rmtree(art,ignore_errors=True); os.makedirs(art)
    mb=f'{W}/out/mut{slot}/fuzz'
    p=run(mb,'-max_len=3000','-max_total_time=90',f'-artifact_prefix={art}/',f'{W}/corpus',f'{W}/seeds')
    v=verdict(p.stderr)
    if not v:
        status,why='NOT DETECTED',''
    elif v[0]=='undetermined':
        status,why='UNDETERMINED',v[1]
    else:
        # a kill counts only if the input fails again on the mutant and is clean on the unmutated build of the same tree
        a=sorted(glob.glob(art+'/*'))
        if not a:
            status,why='UNDETERMINED','no input saved: '+v[1]
        else:
            again=verdict(run(mb,'-runs=1',f'-artifact_prefix={art}/r-',a[0]).stderr)
            clean=run(f'{W}/out/{CONTROL[b]}/fuzz','-runs=1',f'-artifact_prefix={art}/c-',a[0])
            cv=verdict(clean.stderr)
            if cv or clean.returncode: status,why='FALSE KILL','the unmutated build fails on the input too: %s'%(cv,)
            elif not again or again[0]=='undetermined': status,why='UNDETERMINED','does not fail again: '+v[1]
            else: status,why='killed',v[0]+': '+v[1]+'; the unmutated build is clean on the input'
    tally[status]=tally.get(status,0)+1
    if status=='killed': reasons[v[0]+': '+v[1]]=reasons.get(v[0]+': '+v[1],0)+1
    print('%-8s %-20s %6.1fs %-12s %s'%(mid,os.path.basename(f),time.time()-t0,status,why),flush=True)
print('totals:',tally)
print('distinct reasons of the kills: %d; the most frequent: %s'%(len(reasons),sorted(reasons.items(),key=lambda x:-x[1])[:4]))
