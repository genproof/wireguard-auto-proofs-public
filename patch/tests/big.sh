#!/usr/bin/env bash
# patch/tests/big.sh [poly1305|aead|all]: messages, associated data and poly1305_update chunks of about 2^32 bytes, and
# single poly1305_update calls of 2 GiB and more, against the reference primitives of harness/common.h, natively (gcc -O2,
# no sanitizers: 4 GiB buffers; each case in a child process), on the three stages.  On C3 every case must give the RFC 8439
# result.  On C1 the cases of 2^32 bytes and more fail, and C2 must print what C1 prints, the same crash included.  Needs about
# 17 GiB of memory.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$HERE/../.." && pwd)
CASES=${1:-all}
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-big.XXXXXX"); trap 'rm -rf "$W"' EXIT
run() {   # run c1|c2|c3
  local v=$1
  "$R/patch/tests/stage.sh" "$W/$v" "$v" >/dev/null
  (cd "$W/$v" && gcc -std=gnu11 -O2 -g -w -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include \
    -isystem "$(gcc -print-file-name=include)" -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1 "$HERE/big.c" \
    lib/crypto/blake2s.c lib/crypto/chacha.c lib/crypto/chacha-block-generic.c lib/crypto/poly1305.c \
    lib/crypto/poly1305-donna32.c lib/crypto/chacha20poly1305.c patch/wg_shim.c drivers/net/wireguard/noise.c \
    drivers/net/wireguard/cookie.c lib/crypto/curve25519.c lib/crypto/curve25519-fiat32.c -o "$W/big_$v")
  "$W/big_$v" "$CASES" > "$W/$v.txt" 2>&1 || true
}
run c3; run c1; run c2
cat "$W/c3.txt"
fail=0
grep -q 'all cases = RFC 8439' "$W/c3.txt" || { echo "big.sh: C3 fails a case"; fail=1; }
if cmp -s "$W/c1.txt" "$W/c2.txt"; then echo "big.sh: C2 prints what C1 prints on every case"
else diff "$W/c1.txt" "$W/c2.txt"; echo "big.sh: C2 DIFFERS from C1"; fail=1; fi
exit $fail
