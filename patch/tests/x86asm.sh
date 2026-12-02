#!/usr/bin/env bash
# patch/tests/x86asm.sh [ITERATIONS] [CURVE_PAIRS]: the configuration against the code an x86_64
# kernel runs.  Upstream's lib/crypto/{chacha,poly1305,blake2s,curve25519}.c with their x86_64 hooks and the assembly they
# call, on the shim, are linked with this repository's generic C and compared through the public API, at each level of the
# kernel's own dispatch that this CPU can run.  A level it cannot run is reported as not run.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)/x86asm
R=$(cd "$HERE/../../.." && pwd)
U=$("$R/patch/upstream.sh"); X=$U/lib/crypto/x86
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-x86.XXXXXX"); trap 'rm -rf "$W"' EXIT
"$R/patch/tree.sh" "$W/orig" --orig >/dev/null
"$R/patch/tree.sh" "$W/patched" >/dev/null
FL=(-std=gnu11 -O2 -g0 -w -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include)
echo 'unsigned char nondet_u8(void){return 0;} unsigned nondet_u32(void){return 0;} unsigned long nondet_size(void){return 0;} void nondet_bytes(unsigned char *b, unsigned long n){}' > "$W/nd.c"
cat > "$W/set.c" <<'C'
int x86_level; void x86_reset_chacha(void), x86_reset_poly1305(void), x86_reset_blake2s(void), x86_reset_curve25519(void);
void A_x86_set(int l) { x86_level = l; x86_reset_chacha(); x86_reset_poly1305(); x86_reset_blake2s(); x86_reset_curve25519(); }
C
keep() { local p=$1 o=$2; shift 2; local k=(); for n in chacha hchacha poly1305 blake2s curve25519 curve25519_public aead; do k+=(--keep-global-symbol="${p}_$n"); done
  ld -r -o "$o.o" "$@"; objcopy "${k[@]}" --keep-global-symbol=A_x86_set "$o.o" "$o.l.o"; }

mkdir -p "$W/g"
( cd "$W/patched"
  for u in lib/crypto/chacha.c lib/crypto/chacha-block-generic.c lib/crypto/poly1305.c lib/crypto/poly1305-donna32.c lib/crypto/blake2s.c \
           lib/crypto/chacha20poly1305.c lib/crypto/curve25519.c lib/crypto/curve25519-fiat32.c patch/wg_shim.c; do
    gcc "${FL[@]}" -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1 -c "$u" -o "$W/g/$(basename "$u" .c).o"
  done
  gcc "${FL[@]}" -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1 -DSIDE=G_ -c "$HERE/side.c" -o "$W/g/side.o" )
keep G "$W/G" "$W"/g/*.o

test_of() {   # test_of NAME X86_DIR ITERATIONS PAIRS: builds the upstream side from X86_DIR and runs the comparison
  local n=$1 x=$2 d=$W/$1; mkdir -p "$d"
  perl "$x/poly1305-x86_64-cryptogams.pl" > "$d/poly1305-x86_64.S"
  for s in "$x/chacha-ssse3-x86_64.S" "$x/chacha-avx2-x86_64.S" "$x/chacha-avx512vl-x86_64.S" "$x/blake2s-core.S" "$d/poly1305-x86_64.S"; do
    gcc -c -D__ASSEMBLY__ -I"$HERE/stub" "$s" -o "$d/$(basename "$s" .S).asm.o"
  done
  local A=(-I"$HERE/stub" -I"$x" -include "$HERE/pre.h" -I. -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=11)
  ( cd "$W/orig"
    gcc "${FL[@]}" "${A[@]}" -DUNIT=1 -DCONFIG_CRYPTO_LIB_CHACHA_ARCH -c "$HERE/arch.c" -o "$d/chacha.o"
    gcc "${FL[@]}" "${A[@]}" -DUNIT=2 -DCONFIG_CRYPTO_LIB_POLY1305_ARCH -c "$HERE/arch.c" -o "$d/poly1305.o"
    gcc "${FL[@]}" "${A[@]}" -DUNIT=3 -DCONFIG_CRYPTO_LIB_BLAKE2S_ARCH -c "$HERE/arch.c" -o "$d/blake2s.o"
    gcc "${FL[@]}" "${A[@]}" -DUNIT=4 -DCONFIG_CRYPTO_LIB_CURVE25519_ARCH -c "$HERE/arch.c" -o "$d/curve25519.o"
    for u in lib/crypto/chacha-block-generic.c lib/crypto/chacha20poly1305.c lib/crypto/curve25519-fiat32.c patch/wg_shim.c; do
      gcc "${FL[@]}" -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=11 -c "$u" -o "$d/$(basename "$u" .c).o"
    done
    gcc "${FL[@]}" -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=11 -DSIDE=A_ -c "$HERE/side.c" -o "$d/side.o"
    gcc -O2 -w -c "$W/set.c" -o "$d/set.o" )
  keep A "$d/A" "$d"/*.o
  gcc -O2 -w "$HERE/main.c" "$W/nd.c" "$d/A.l.o" "$W/G.l.o" -o "$d/t"
  "$d/t" "$3" "$4"
}

test_of real "$X" "${1:-200000}" "${2:-3000}"; r=$?

# control: wrong assembly at each level must be seen, or the levels above did not run it
cp -r "$X" "$W/x"
sed -i -e 's/\bpaddd\b/psubd/' "$W/x/chacha-ssse3-x86_64.S" "$W/x/blake2s-core.S"
sed -i -e 's/\bvpaddd\b/vpsubd/' "$W/x/chacha-avx2-x86_64.S"
sed -i -e 's/\bvpaddq\b/vpsubq/' -e 's/\badc\b/sbb/' "$W/x/poly1305-x86_64-cryptogams.pl"
sed -i -e 's/adcxq/adoxq/' "$W/x/curve25519.h"
echo "control (wrong assembly, each primitive must differ at its level):"
test_of control "$W/x" 2000 50 || true
exit $r
