#!/usr/bin/env bash
# patch/tests/directcheck.sh: direct comparisons of what the other tests reach only in part.  Each check prints what it found and
# fails if the claim does not hold:
#   overlap   the kernel's crypto_xor_cpy and the shim's agree when dst starts any number of bytes after src, or before;
#   flood     noise.c's flood test gives the same result under gcc and under ccomp, on every pair (needs ccomp);
#   edge      blake2s_final at the outlens around 32, and the bytes of a poly1305 context after final, equal upstream's;
#   variants  hacl64 against fiat32, donna64 against donna32, on random and edge inputs;
#   direct    upstream's and the patched blake2s_final and curve25519_generic in one process.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)/directcheck
R=$(cd "$HERE/../../.." && pwd)
U=$("$R/patch/upstream.sh")
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-res.XXXXXX"); trap 'rm -rf "$W"' EXIT
"$R/patch/tree.sh" "$W/orig" --orig >/dev/null
"$R/patch/tree.sh" "$W/patched" >/dev/null
T=$W/patched
INC=(-Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1)
fail=0

# overlap
E=$T/patch/shimtest/env; mkdir -p "$W/up/include/crypto"
cp "$U/lib/crypto/utils.c" "$U/lib/crypto/memneq.c" "$W/up/"; cp "$U/include/crypto/utils.h" "$W/up/include/crypto/"
gcc -std=gnu11 -O2 -w -DUPSTREAM -DCONFIG_HAVE_EFFICIENT_UNALIGNED_ACCESS=1 -DCONFIG_64BIT=1 -include "$E/upstream_extra.h" \
  -I"$W/up" -I"$W/up/include" -I"$E" -I"$T/patch/shimtest" -I"$T/patch/include" -I"$T/drivers/net/wireguard" -I"$T/include" \
  -I"$T/quickproof/include" "$HERE/overlap.c" "$W/up/utils.c" "$W/up/memneq.c" -o "$W/ov_k"
echo 'unsigned char nondet_u8(void){return 0;} unsigned nondet_u32(void){return 0;} unsigned long nondet_size(void){return 0;} void nondet_bytes(unsigned char *b, unsigned long n){}' > "$W/nd.c"
(cd "$T" && gcc -std=gnu11 -O2 -w "${INC[@]}" "$HERE/overlap.c" patch/wg_shim.c "$W/nd.c" -o "$W/ov_s")
"$W/ov_k" > "$W/ov_k.txt"; "$W/ov_s" > "$W/ov_s.txt"
if cmp -s "$W/ov_k.txt" "$W/ov_s.txt"; then echo "overlap: kernel and shim agree on $(wc -l < "$W/ov_k.txt") overlaps"; else echo "overlap: DIFFERENT"; diff "$W/ov_k.txt" "$W/ov_s.txt" | head; fail=1; fi

# flood
if command -v ccomp >/dev/null; then
  (cd "$T" && gcc -std=gnu11 -O1 -w "${INC[@]}" "$HERE/flood.c" -o "$W/fl_g" && ccomp -fall -w "${INC[@]}" "$HERE/flood.c" -o "$W/fl_c")
  "$W/fl_g" > "$W/fl_g.txt"; "$W/fl_c" > "$W/fl_c.txt"
    if cmp -s "$W/fl_g.txt" "$W/fl_c.txt"; then echo "flood: gcc and ccomp agree on $(wc -l < "$W/fl_g.txt") operand pairs"; else echo "flood: DIFFERENT"; fail=1; fi
else echo "flood: not run (no ccomp)"; fi

# edge
for t in orig patched; do
  (cd "$W/$t" && gcc -std=gnu11 -O3 -w -g0 "${INC[@]}" "$HERE/edge.c" lib/crypto/blake2s.c lib/crypto/poly1305.c lib/crypto/poly1305-donna32.c \
     patch/wg_shim.c -o "$W/edge_$t" && "$W/edge_$t" > "$W/edge_$t.txt")
done
if cmp -s "$W/edge_orig.txt" "$W/edge_patched.txt"; then echo "edge: same bytes as upstream"; else echo "edge: DIFFERENT"; fail=1; fi

# variants
(cd "$W/orig" && gcc -std=gnu11 -O2 -w "${INC[@]}" -include "$HERE/variants_pre.h" -Dcurve25519_generic=hacl_curve25519_generic \
   -c "$U/lib/crypto/curve25519-hacl64.c" -o "$W/hacl.o"
 gcc -std=gnu11 -O2 -w "${INC[@]}" -include "$HERE/variants_pre.h" -Dpoly1305_core_setkey=d64_poly1305_core_setkey \
   -Dpoly1305_core_blocks=d64_poly1305_core_blocks -Dpoly1305_core_emit=d64_poly1305_core_emit -c "$U/lib/crypto/poly1305-donna64.c" -o "$W/d64.o"
 gcc -std=gnu11 -O2 -w "${INC[@]}" "$HERE/variants.c" lib/crypto/curve25519-fiat32.c lib/crypto/poly1305-donna32.c patch/wg_shim.c \
   "$W/hacl.o" "$W/d64.o" -o "$W/variants")
"$W/variants" | sed 's/^/variants: /' | tee "$W/var.txt"
if grep -qv ' 0 differ' "$W/var.txt"; then fail=1; fi

# direct
for p in U:orig P:patched; do
  x=${p%%:*}; t=${p##*:}
  (cd "$W/$t" && gcc -std=gnu11 -O3 -w -g0 -fno-strict-aliasing -fwrapv "${INC[@]}" -c lib/crypto/blake2s.c -o "$W/$x.b.o"
   gcc -std=gnu11 -O3 -w -g0 -fno-strict-aliasing -fwrapv "${INC[@]}" -c lib/crypto/curve25519-fiat32.c -o "$W/$x.c.o")
  ld -r -o "$W/$x.o" "$W/$x.b.o" "$W/$x.c.o"
  objcopy --keep-global-symbol=blake2s_final --keep-global-symbol=curve25519_generic "$W/$x.o" "$W/$x.k.o"
  objcopy --redefine-sym blake2s_final=${x}_blake2s_final --redefine-sym curve25519_generic=${x}_curve25519_generic "$W/$x.k.o" "$W/$x.l.o"
done
gcc -O2 -w "$HERE/direct.c" "$W/U.l.o" "$W/P.l.o" -o "$W/direct"
"$W/direct" || fail=1
exit $fail
