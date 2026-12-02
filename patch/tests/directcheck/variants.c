/* x86_64's generic variants (hacl64, donna64) against the verified ones (fiat32, donna32), upstream text */
#include "quickproof_kernel.h"
#include <crypto/curve25519.h>
#include <crypto/internal/poly1305.h>
#include <stdio.h>
#include <string.h>
uint8_t nondet_u8(void){return 0;} uint32_t nondet_u32(void){return 0;} size_t nondet_size(void){return 0;}
void nondet_bytes(uint8_t *b, size_t n){(void)b;(void)n;}
void hacl_curve25519_generic(u8 *, const u8 *, const u8 *);
void d64_poly1305_core_setkey(struct poly1305_core_key *, const u8 *);
void d64_poly1305_core_blocks(struct poly1305_state *, const struct poly1305_core_key *, const void *, unsigned, u32);
void d64_poly1305_core_emit(const struct poly1305_state *, const u32 *, void *);
static u64 rs=88172645463325252ULL; static u64 r(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static void fill(u8*b,int n){int k=r()%8; for(int i=0;i<n;i++) b[i]= k==0?0:k==1?0xff:(u8)r(); if(k==2){ memset(b,0xff,n); b[0]=0xed-(r()%20); if(n==32)b[31]=r()&1?0x7f:0xff; } }
int main(void){
	long bad=0, n=0;
	for(long it=0;it<300000;it++){ u8 s[32],p[32],a[32],b[32]; fill(s,32); fill(p,32);
		curve25519_generic(a,s,p); hacl_curve25519_generic(b,s,p); n++;
		if(memcmp(a,b,32)){ if(bad++<3){printf("X25519 differs\n");} } }
	printf("X25519 %ld cases, %ld differ\n",n,bad);
	bad=0;n=0;
	for(long it=0;it<2000000;it++){ u8 k[32],m[160],o1[16],o2[16]; fill(k,32); unsigned nb=r()%10; fill(m,16*nb); u32 hi=r()&1; u32 nonce[4]={r(),r(),r(),r()};
		if(r()%4==0) memset(nonce,0xff,16);
		struct poly1305_core_key k1,k2; struct poly1305_state s1,s2;
		memset(&s1,0,sizeof s1); memset(&s2,0,sizeof s2);
		poly1305_core_setkey(&k1,k); d64_poly1305_core_setkey(&k2,k);
		poly1305_core_blocks(&s1,&k1,m,nb,hi); d64_poly1305_core_blocks(&s2,&k2,m,nb,hi);
		poly1305_core_emit(&s1,nonce,o1); d64_poly1305_core_emit(&s2,nonce,o2); n++;
		if(memcmp(o1,o2,16)){ if(bad++<3)printf("poly differs\n"); } }
	printf("Poly1305 %ld cases, %ld differ\n",n,bad);
	return 0;
}
