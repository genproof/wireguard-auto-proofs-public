// SPDX-License-Identifier: GPL-2.0
/* patch/tests/x86asm/arch.c: upstream's library file with its x86_64 hook, one unit per -DUNIT; x86_reset_* runs the
 * kernel's own dispatch again at the level the test chose. */
#if UNIT == 1
#include "lib/crypto/chacha.c"
void x86_reset_chacha(void)
{
	chacha_use_simd.on = chacha_use_avx2.on = chacha_use_avx512vl.on = 0;
	chacha_mod_init_arch();
}
#elif UNIT == 2
#include "lib/crypto/poly1305.c"
void x86_reset_poly1305(void)
{
	poly1305_use_avx.on = poly1305_use_avx2.on = poly1305_use_avx512.on = 0;
	poly1305_mod_init_arch();
}
#elif UNIT == 3
#include "lib/crypto/blake2s.c"
void x86_reset_blake2s(void)
{
	blake2s_use_ssse3.on = blake2s_use_avx512.on = 0;
	blake2s_mod_init_arch();
}
#else
#include "lib/crypto/curve25519.c"
void x86_reset_curve25519(void)
{
	curve25519_use_bmi2_adx.on = 0;
	curve25519_mod_init_arch();
}
#endif
