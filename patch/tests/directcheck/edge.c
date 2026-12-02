#include "quickproof_kernel.h"
#include <crypto/blake2s.h>
#include <crypto/poly1305.h>
#include <stdio.h>
#include <string.h>
uint8_t nondet_u8(void){return 0;} uint32_t nondet_u32(void){return 0;} size_t nondet_size(void){return 0;}
void nondet_bytes(uint8_t *b, size_t n){for(size_t i=0;i<n;i++)b[i]=i;}
static void hex(const char *n,const u8 *p,size_t l){printf("%s ",n);for(size_t i=0;i<l;i++)printf("%02x",p[i]);printf("\n");}
int main(void){
	/* blake2s_final around the largest outlen: above 32 it reads on into the context, in both trees alike */
	for (unsigned ol = 31; ol <= 36; ol++) {
		struct blake2s_ctx c; u8 out[160]; memset(out,0xee,sizeof out);
		blake2s_init(&c, ol);
		blake2s_update(&c,(const u8*)"abc",3);
		blake2s_final(&c,out);
		printf("outlen %u: ",ol); hex("",out,40);
	}
	/* P19: padding after final */
	{ struct poly1305_desc_ctx d; u8 key[32]={1,2,3},mac[16];
	  memset(&d,0xcc,sizeof d); poly1305_init(&d,key);
	  printf("sizeof desc %zu buflen@%zu s@%zu state@%zu\n",sizeof d,offsetof(struct poly1305_desc_ctx,buflen),offsetof(struct poly1305_desc_ctx,s),offsetof(struct poly1305_desc_ctx,state));
	  hex("before final",(u8*)&d,sizeof d);
	  poly1305_update(&d,key,5); poly1305_final(&d,mac); hex("after final",(u8*)&d,sizeof d); }
	return 0;
}
