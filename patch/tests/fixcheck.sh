#!/usr/bin/env bash
# patch/tests/fixcheck.sh: each fix changes behaviour at its documented trigger and nowhere else.  poly1305_update and
# chacha_crypt of upstream and of this repository, the arch hooks replaced by recorders, on every buffered state and on
# lengths around 2^31, 2^32 and 2^33: below the trigger every call and the context's buffer must be upstream's, at it they must
# differ.  Cheap: nothing is computed or allocated (a sparse mapping).  Controls: wrong triggers must be seen.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)/fixcheck
R=$(cd "$HERE/../../.." && pwd)
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-fix.XXXXXX"); trap 'rm -rf "$W"' EXIT
"$R/patch/tree.sh" "$W/orig" --orig >/dev/null
"$R/patch/tree.sh" "$W/patched" >/dev/null
FL=(-std=gnu11 -O1 -g0 -w -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1
    -I"$HERE/stub" -DCONFIG_CRYPTO_LIB_POLY1305_ARCH -DCONFIG_CRYPTO_LIB_CHACHA_ARCH)
echo 'unsigned char nondet_u8(void){return 0;} unsigned nondet_u32(void){return 0;} unsigned long nondet_size(void){return 0;} void nondet_bytes(unsigned char *b, unsigned long n){}' > "$W/nd.c"
side() {   # side TREE PREFIX: PREFIX.l.o with only the side's API global
  local t=$1 p=$2; mkdir -p "$W/$p"
  ( cd "$t"
    for u in lib/crypto/chacha.c lib/crypto/poly1305.c patch/wg_shim.c; do gcc "${FL[@]}" -c "$u" -o "$W/$p/$(basename "$u" .c).o"; done
    gcc "${FL[@]}" -DSIDE="${p}_" -c "$HERE/side.c" -o "$W/$p/side.o" )
  ld -r -o "$W/$p.o" "$W/$p"/*.o
  objcopy --keep-global-symbol="${p}_poly_start" --keep-global-symbol="${p}_poly_update" --keep-global-symbol="${p}_poly_buflen" \
    --keep-global-symbol="${p}_poly_buf" --keep-global-symbol="${p}_chacha" --keep-global-symbol=fix_record "$W/$p.o" "$W/$p.l.o"
}
prog() { side "$1" F; gcc -O1 -w "$HERE/main.c" "$W/nd.c" "$W/U.l.o" "$W/F.l.o" -o "$W/t"; }
side "$W/orig" U
prog "$W/patched"
"$W/t"
control() {   # control NAME FILE OLD NEW: a wider or narrower trigger must be seen
  cp -r "$W/patched" "$W/c"
  python3 - "$W/c/$2" "$3" "$4" <<'PY'
import sys
p, old, new = sys.argv[1:]
s = open(p).read()
assert s.count(old) == 1, old
open(p, 'w').write(s.replace(old, new))
PY
  prog "$W/c"
  if "$W/t" > "$W/ctl.txt" 2>&1; then echo "control $1: not seen"; exit 1; else echo "control $1: $(grep -am1 -E 'DIFFERS|same at' "$W/ctl.txt" | cut -c1-90)"; fi
  rm -rf "$W/c"
}
control C1 lib/crypto/chacha.c 'while (bytes > UINT_MAX) {' 'while (bytes > UINT_MAX - 64) {'
control C2 lib/crypto/chacha.c 'while (bytes > UINT_MAX) {' 'while (bytes > UINT_MAX + 1UL) {'
control C3 lib/crypto/poly1305.c 'round_down(min(nbytes, UINT_MAX),' 'round_down(min(nbytes, UINT_MAX - 64),'
