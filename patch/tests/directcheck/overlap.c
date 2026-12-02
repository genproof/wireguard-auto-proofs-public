#include "quickproof_kernel.h"
#include <crypto/utils.h>
#include <stdio.h>
#include <string.h>
int main(void){
	static u8 stream[64]; for(int i=0;i<64;i++) stream[i]=i*7+1;
	/* chacha_crypt_generic's call, with dst overlapping src by k bytes in either direction */
	for (int k=-9;k<=9;k++){ u8 buf[160]; for(int i=0;i<160;i++) buf[i]=i;
		u8 *src=buf+32, *dst=buf+32+k;
		crypto_xor_cpy(dst,src,stream,64);
		unsigned h=0; for(int i=0;i<160;i++) h=h*131+buf[i];
		printf("cpy const64 k=%d %08x\n",k,h);
	}
	for (int k=-3;k<=3;k++){ u8 buf[160]; volatile unsigned n=37; for(int i=0;i<160;i++) buf[i]=i;
		u8 *src=buf+32, *dst=buf+32+k;
		crypto_xor_cpy(dst,src,stream,n);
		unsigned h=0; for(int i=0;i<160;i++) h=h*131+buf[i];
		printf("cpy var37 k=%d %08x\n",k,h);
	}
	return 0;
}
