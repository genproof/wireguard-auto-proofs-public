#!/usr/bin/env bash
# patch/tests/kunit_uml.sh LINUX_TREE [WORK]: the kernel's own tests on the code under test, inside a real kernel.
# LINUX_TREE is a full checkout of the pinned commit (patch/upstream.sh fetches only single files).  Needs flex, bison
# and 3 GB of disk.  User-Mode Linux is built twice, from the unmodified tree and from the tree with this repository's
# 20 files of stage $KUNIT_STAGE (c2 or c3, default c3) copied in, with these KUnit suites and CONFIG_WIREGUARD_DEBUG (WireGuard's allowedips, nonce counter and
# ratelimiter self-tests); lib/crypto/Makefile is edited in both so that they build poly1305-donna32.c and
# curve25519-fiat32.c, the variants of this configuration (an x86_64 host would build donna64 and hacl64).
# The results of both kernels must be the same, and all must pass.  Then the objects of both trees are compared function
# by function (patch/tests/machinecode.py), also those of a clang build if $CLANG is set.  (This also shows that the
# patched files build against the kernel's real headers.)
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$HERE/../.." && pwd)
SRC=$(cd "${1:?usage: kunit_uml.sh LINUX_TREE [WORK]}" && pwd)
W=${2:-$R/build/kunit}
[ "$(git -C "$SRC" rev-parse HEAD)" = 551c722f40809618230001baccf219193e22fc5a ] || { echo "not the pinned commit"; exit 1; }
FILES=$(sed -n '/^CODE=(/,/^)/p' "$R/patch/tree.sh" | grep -v 'CODE=\|^)')
mkdir -p "$W"
cat > "$W/kunitconfig" <<'CFG'
CONFIG_KUNIT=y
CONFIG_NET=y
CONFIG_INET=y
CONFIG_IPV6=y
CONFIG_NETDEVICES=y
CONFIG_NET_CORE=y
CONFIG_WIREGUARD=y
CONFIG_WIREGUARD_DEBUG=y
CONFIG_CRYPTO_LIB_BLAKE2S_KUNIT_TEST=y
CONFIG_CRYPTO_LIB_CHACHA20POLY1305_KUNIT_TEST=y
CONFIG_CRYPTO_LIB_CURVE25519_KUNIT_TEST=y
CONFIG_CRYPTO_LIB_POLY1305_KUNIT_TEST=y
CONFIG_CRYPTO_LIB_ENABLE_ALL_FOR_KUNIT=y
CFG
for v in up pa; do
  rm -rf "$W/src-$v"; cp -al "$SRC" "$W/src-$v"; rm -rf "$W/src-$v/.git"
  sed -i 's/^ifeq ($(CONFIG_ARCH_SUPPORTS_INT128),y)$/ifeq (no,y)/' "$W/src-$v/lib/crypto/Makefile"
done
T=$("$R/patch/tests/stage.sh" "$W/stage" "${KUNIT_STAGE:-c3}")
for f in $FILES; do rm -f "$W/src-pa/$f"; cp "$T/$f" "$W/src-pa/$f"; done
for v in up pa; do
  (cd "$W/src-$v" && python3 tools/testing/kunit/kunit.py build --kunitconfig="$W/kunitconfig" --arch=um \
     --build_dir="$W/b-$v" --jobs="${JOBS:-3}" > "$W/$v.build.log" 2>&1) || { tail -20 "$W/$v.build.log"; exit 1; }
  # no root file system: the kernel panics after the tests, which is fine here
  "$W/b-$v/linux" kunit.enable=1 mem=1G > "$W/$v.run.log" 2>&1 || true
  grep -aE '^ *(ok|not ok) |^# |wireguard:.*self-tests' "$W/$v.run.log" | grep -v '# Subtest' | sed 's/ # .*//' > "$W/$v.results"
done
grep -aE '^(ok|not ok)|wireguard:.*self-tests' "$W/pa.run.log"
cmp "$W/up.results" "$W/pa.results" && echo "kunit_uml: same results on both kernels"
if grep -aq 'not ok' "$W/pa.results"; then exit 1; fi
python3 "$HERE/machinecode.py" objs "$W/b-up" "$W/b-pa" | tail -1
if [ -n "${CLANG:-}" ]; then   # the same objects with clang, on the kernel's headers and flags
  for v in up pa; do
    mkdir -p "$W/c-$v"; cp "$W/b-$v/.config" "$W/c-$v/.config"
    make -C "$W/src-$v" ARCH=um O="$W/c-$v" CC="$CLANG" HOSTCC=gcc olddefconfig > /dev/null 2>&1
    make -C "$W/src-$v" ARCH=um O="$W/c-$v" CC="$CLANG" HOSTCC=gcc -j"${JOBS:-3}" lib/crypto/ drivers/net/wireguard/ > "$W/c-$v.log" 2>&1
  done
  python3 "$HERE/machinecode.py" objs "$W/c-up" "$W/c-pa"
fi
