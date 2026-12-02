#!/usr/bin/env python3
"""patched lines (added in the diff against upstream) with their execution counts, from out/cov/cov.lcov"""
import subprocess,re,sys,collections
W=sys.argv[1]+'/trees'
T=sys.argv[2] if len(sys.argv)>2 else 'patched'
FILES="drivers/net/wireguard/noise.c drivers/net/wireguard/cookie.c patch/counter_validate.c lib/crypto/blake2s.c lib/crypto/chacha-block-generic.c lib/crypto/chacha.c lib/crypto/poly1305.c lib/crypto/chacha20poly1305.c lib/crypto/curve25519-fiat32.c include/crypto/internal/poly1305.h include/crypto/chacha.h".split()
cov=collections.defaultdict(dict); cur=None
for l in open(sys.argv[1]+'/out/cov/cov.lcov'):
    l=l.strip()
    if l.startswith('SF:'): cur=l[3:]
    elif l.startswith('DA:'):
        a,b=l[3:].split(',')[:2]; cov[cur][int(a)]=max(cov[cur].get(int(a),0),int(b))
tot=hit=0; miss=[]
for f in FILES:
    r=subprocess.run(['diff','--unchanged-line-format=','--old-line-format=','--new-line-format=%dn\n',f'{W}/orig/{f}',f'{W}/{T}/{f}'],capture_output=True,text=True).stdout
    added=[int(x) for x in r.split()]
    src=open(f'{W}/{T}/{f}').read().split('\n')
    keys=[k for k in cov if k.endswith(f)]
    c={}
    for k in keys:
        for a,b in cov[k].items(): c[a]=max(c.get(a,0),b)
    for n in added:
        if n not in c: continue    # not an executable line (comment, brace, #if)
        tot+=1
        if c[n]>0: hit+=1
        else: miss.append((f,n,src[n-1].strip()))
print('patched executable lines',tot,'hit',hit)
for m in miss: print('NOT HIT',*m)
# whole-file coverage of the units
for f in FILES+["lib/crypto/poly1305-donna32.c","lib/crypto/curve25519.c","patch/wg_shim.c"]:
    keys=[k for k in cov if k.endswith(f)]
    c={}
    for k in keys:
        for a,b in cov[k].items(): c[a]=max(c.get(a,0),b)
    z=[a for a,b in sorted(c.items()) if b==0]
    print('%-45s %5d lines, %4d not hit %s'%(f,len(c),len(z),z))
