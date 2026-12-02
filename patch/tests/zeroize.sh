#!/usr/bin/env bash
# patch/tests/zeroize.sh: erasure, in the one text there is.
#   1. patch/tests/zeroize.c with gcc -O3 (and $CLANG if set), with the kernel's flags and without, and with ccomp, which
#      compiles the Clight;
#   2. control: the same with the barrier taken out of memzero_explicit: gcc -O3 must lose the erasure, or the test proves
#      nothing;
#   3. gcc -O3's object of curve25519-fiat32.c calls the barrier, and has more stores than it has without it;
#   4. what clightgen produces: memzero_explicit is memset then nondet_bytes(s, 0), and each unit calls it at least as many
#      times as upstream's text names it.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$HERE/../.." && pwd)
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-zero.XXXXXX"); trap 'rm -rf "$W"' EXIT
cd "$R"
INC=(-Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1)
KF=(-fno-strict-aliasing -fwrapv -fno-delete-null-pointer-checks)
fail=0
build() {   # build CC OUT FLAGS...
  local cc=$1 o=$2; shift 2
  local B=("$cc" "$@" "${INC[@]}")
  "${B[@]}" -Dfree=t_free -c patch/wg_shim.c -o "$W/shim.o"
  "${B[@]}" -c lib/crypto/curve25519-fiat32.c -o "$W/fiat.o"
  "${B[@]}" -c patch/tests/zeroize.c -o "$W/t.o"
  "$cc" "$W/t.o" "$W/shim.o" "$W/fiat.o" -o "$o"
}
for cc in gcc ${CLANG:-}; do
  for fl in "" "${KF[*]}"; do
    # shellcheck disable=SC2086
    build "$cc" "$W/t" -std=gnu11 -O3 -g0 -w -fno-stack-protector $fl
    echo "== $cc -O3 $fl"
    "$W/t" || fail=1
  done
done
if command -v ccomp >/dev/null; then
  build ccomp "$W/t" -fall -w
  echo "== ccomp -fall (the Clight)"
  "$W/t" || fail=1
fi

# 2. the control
cp -r patch/include "$W/nobar"
python3 - "$W/nobar/quickproof_kernel.h" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
old = "\tmemset(s, 0, count);\n\tnondet_bytes((uint8_t *)s, 0);\n"
assert s.count(old) == 1
open(p, 'w').write(s.replace(old, "\tmemset(s, 0, count);\n"))
PY
INC0=("${INC[@]}"); INC=(-I"$W/nobar" "${INC0[@]:1}")
build gcc "$W/t0" -std=gnu11 -O3 -g0 -w -fno-stack-protector
INC=("${INC0[@]}")
cp "$W/fiat.o" "$W/fiat0.o"
c=$("$W/t0" | head -1 || true)
case "$c" in
  *"left on the stack: 0") echo "control: the erasure survives without the barrier, so the test proves nothing"; fail=1 ;;
  *) echo "control, gcc -O3 without the barrier: $c" ;;
esac

# 3. the object
gcc -std=gnu11 -O3 -g0 -w -fno-stack-protector "${INC[@]}" -c lib/crypto/curve25519-fiat32.c -o "$W/fiat.o"
n=$(objdump -dr "$W/fiat.o" | grep -c 'nondet_bytes' || true)
echo "gcc -O3, curve25519-fiat32.o: calls of the barrier: $n"
[ "$n" -gt 0 ] || fail=1
zeros() { objdump -d --no-show-raw-insn "$1" | awk '/^[0-9a-f]+ <curve25519_generic>:/ { on = 1; next } /^$/ { on = 0 } on' \
          | grep -cE 'mov[a-z]* +\$0x0,|movups +%xmm[0-9]+,|movaps +%xmm[0-9]+,|movdqa +%xmm[0-9]+,|rep stos|call.*memset' || true; }
a=$(zeros "$W/fiat.o"); b=$(zeros "$W/fiat0.o")
echo "gcc -O3, curve25519_generic: zeroing instructions and vector stores: $a with the barrier, $b without"
[ "$a" -gt "$b" ] || fail=1

# 4. clightgen
if command -v clightgen >/dev/null; then
  U=$("$R/patch/upstream.sh")
  mkdir -p "$W/cl"
  for f in patch/wg_shim.c drivers/net/wireguard/noise.c drivers/net/wireguard/cookie.c lib/crypto/curve25519-fiat32.c \
           lib/crypto/chacha20poly1305.c lib/crypto/blake2s.c; do
    b=$(basename "$f" .c)
    cp "$f" "$W/cl/$b.c"
    if ! clightgen -normalize -dclight -w "${INC[@]}" -I"$(dirname "$f")" -isystem "$(gcc -print-file-name=include)" "$W/cl/$b.c" -o "$W/cl/$b.v"; then
      echo "clightgen rejects $f"; fail=1; continue
    fi
    mv "$b.light.c" "$W/cl/"
    if [ "$f" != patch/wg_shim.c ]; then
      a=$(grep -c 'memzero_explicit(' "$W/cl/$b.light.c" || true)
      u=$(grep -c 'memzero_explicit(' "$U/$f" || true)
      echo "clightgen $b: calls of memzero_explicit: $a, upstream's text names it: $u"
      [ "$a" -ge "$u" ] || fail=1
    fi
  done
  python3 - "$W/cl/wg_shim.light.c" <<'PY' || fail=1
import re, sys
s = open(sys.argv[1]).read()
m = re.search(r'void memzero_explicit\([^)]*\)\s*\{(.*?)\n\}', s, re.S)
b = m.group(1) if m else ''
print('clightgen memzero_explicit:', ' '.join(b.split()))
sys.exit(not ('memset' in b and 'nondet_bytes' in b and b.index('memset') < b.index('nondet_bytes')))
PY
fi
exit $fail
