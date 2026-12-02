#!/usr/bin/env bash
# patch/difffuzz/difffuzz.sh: coverage-guided differential fuzzing of the patches.
#
# Two stages are linked into ONE process: each side is the whole set of units plus drv.c, relocated with `ld -r`, every global
# localised but SIDE_run.  fuzz.c gives both sides the same script of API calls; a step folds every observable into a hash (all
# output buffers with their canaries, the handshake, keypairs, cookies, tables in their order, reference counts, warnings,
# allocations and frees in order, every memzero_explicit with its size), and the hashes must agree after every step.  Failures
# are injected (allocation, curve25519, the handshake state changing between two reads), so that branches no input reaches run.
#
# LANE=c1c2 (the default) compares C1 with C2, where nothing may differ.  LANE=c2c3 compares C2 with C3, where nothing may differ
# below the triggers of P22 and P23, which no script reaches; its builds sm1, sm2 have small limits, so that their loops iterate.
# Give each lane an $OUT of its own (default build/difffuzz/LANE); $CLANG: clang with libFuzzer; $CCOMP: ccomp.
#
#   difffuzz.sh build            trees and every build below
#   difffuzz.sh fuzz NAME SECS   one libFuzzer worker of build NAME on the shared corpus (several may run at once)
#   difffuzz.sh replay           the corpus through the gcc builds and every fuzz build, once
#   difffuzz.sh cov [TREE]       the execution count of every line the patch adds, on the corpus, for the tree patched
#                                (default) or small1 or small2
#   difffuzz.sh mutants [IDS]    the mutants of mutants.py for this lane: each must be detected
#
# Builds: f1 clang -O1 ASan+UBSan, kernel flags; f2 clang -O2 ASan+UBSan, no kernel flags; f3 clang -O3 kernel flags; f4 clang
# -O3; k1 (LANE=c1c2) the C1 side on the kernel's own peerlookup.c, memneq.c, utils.c, reference counts and peer release (kenv/),
# which compares the shim on whole protocol runs, without changing a peer's key after init, which no code does; c1 the second
# side compiled by ccomp, the semantics of the theorems; g3, g3p, g2s gcc -O3 with and without the kernel flags and gcc -O2 with
# sanitizers, replay only; lc gcc with quickproof's libc.c linked into the second side, replay only.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd)
R=$(cd "$H/../.." && pwd)
LANE=${LANE:-c1c2}
OUT=${OUT:-$R/build/difffuzz/$LANE}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
CL=${CLANG:-clang}
CLB=$(dirname "$(command -v "$CL")")
KF="-fno-strict-aliasing -fwrapv -fno-delete-null-pointer-checks"
# no dead-stripping of globals: it puts them in COMDAT groups named the same on both sides, and the linker would keep one
# copy of a static for both
SAN="-fsanitize=fuzzer-no-link,address,undefined -fno-sanitize=alignment -fno-sanitize-recover=undefined -fno-sanitize-address-globals-dead-stripping"
UNITS="drivers/net/wireguard/cookie.c patch/counter_validate.c patch/data_header.c lib/crypto/blake2s.c lib/crypto/chacha.c
 lib/crypto/chacha-block-generic.c lib/crypto/poly1305.c lib/crypto/poly1305-donna32.c lib/crypto/chacha20poly1305.c
 lib/crypto/curve25519.c lib/crypto/curve25519-fiat32.c"
base() { echo "-std=gnu11 -w -g -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -I$H -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1"; }

hook() {   # the shim's memzero_explicit reports to the driver, and the driver can reset the once-only warning
  python3 - "$1/patch/include/quickproof_kernel.h" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
old = "static inline void memzero_explicit(void *s, size_t count)\n{\n\tmemset(s, 0, count);\n"
new = "void drv_memzero_hook(void *s, size_t n);\nstatic inline void memzero_explicit(void *s, size_t count)\n{\n\tdrv_memzero_hook(s, count);\n\tmemset(s, 0, count);\n"
assert s.count(old) == 1
open(p, 'w').write(s.replace(old, new))
PY
  echo 'void wg_shim_warn_reset(void) { wg_shim_warned_once = false; }' >> "$1/patch/wg_shim.c"
}
small() {  # small TREE CHACHA_LIMIT POLY_LIMIT
  python3 - "$@" <<'PY'
import sys
t, cl, pl = sys.argv[1:]
def sub(p, old, new):
    s = open(p).read(); assert s.count(old) == 1, old
    open(p, 'w').write(s.replace(old, new))
c = t + '/lib/crypto/chacha.c'
sub(c, '\twhile (bytes > UINT_MAX) {\n', '\twhile (bytes > %s) {\n' % cl)
sub(c, 'round_down(UINT_MAX, CHACHA_BLOCK_SIZE);', 'round_down(%s, CHACHA_BLOCK_SIZE);' % cl)
sub(t + '/lib/crypto/poly1305.c', 'round_down(min(nbytes, UINT_MAX),\n\t\t\t\t\t\t\t   POLY1305_BLOCK_SIZE);',
    'round_down(min(nbytes, %s),\n\t\t\t\t\t\t\t   POLY1305_BLOCK_SIZE);' % pl)
PY
}
trees() {
  rm -rf "$OUT/trees"; mkdir -p "$OUT/trees"
  if [ "$LANE" = c1c2 ]; then
    "$R/patch/tests/stage.sh" "$OUT/trees/orig" c1 >/dev/null; "$R/patch/tests/stage.sh" "$OUT/trees/patched" c2 >/dev/null
  else
    "$R/patch/tests/stage.sh" "$OUT/trees/orig" c2 >/dev/null; "$R/patch/tests/stage.sh" "$OUT/trees/patched" c3 >/dev/null
  fi
  hook "$OUT/trees/orig"; hook "$OUT/trees/patched"
  if [ "$LANE" = c2c3 ]; then
    cp -r "$OUT/trees/patched" "$OUT/trees/small1"; small "$OUT/trees/small1" 127U 16
    cp -r "$OUT/trees/patched" "$OUT/trees/small2"; small "$OUT/trees/small2" 255U 50
  fi
  mkdir -p "$OUT/corpus" "$OUT/logs"
  python3 "$H/seeds.py" "$OUT/seeds"
}
side() {   # side CC TREE PREFIX DIR "FLAGS": DIR/side_l.o
  local cc=$1 t=$2 p=$3 d=$4 fl="$(base) $5"; mkdir -p "$d"; local objs=()
  ( cd "$t"
    for u in $UNITS; do $cc $fl -c "$u" -o "$d/$(basename "$u" .c).o"; done
    $cc $fl -Dcalloc=drv_calloc -Dfree=drv_free -c patch/wg_shim.c -o "$d/wg_shim.o"
    $cc $fl -c "$H/drv_noise.c" -o "$d/drv_noise.o"
    $cc $fl ${DRV_FLAGS:-} -DSIDE_RUN=${p}_run -c "$H/drv.c" -o "$d/drv.o" )
  ld -r -o "$d/side.o" "$d"/*.o
  objcopy --keep-global-symbol=${p}_run "$d/side.o" "$d/side_l.o"
}
sidek() {  # upstream's code on the kernel's own tables, memneq, xor, reference counts and peer release
  local t=$OUT/trees/orig d=$1 U; U=$("$R/patch/upstream.sh"); mkdir -p "$d/inc/crypto"
  cp "$U/drivers/net/wireguard/peerlookup.h" "$H/kenv/peer.h" "$d/inc/"
  python3 - "$t/patch/wg_shim.c" "$d/inc/sg_port.inc" <<'PY'
import sys
s = open(sys.argv[1]).read()
a = s.index('/* ---- QUICKPROOF scatterlists'); b = s.index('/* ---- QUICKPROOF refcount_t')
open(sys.argv[2], 'w').write(s[a:b])
PY
  cp "$U/include/crypto/utils.h" "$d/inc/crypto/"
  local E=$t/patch/shimtest/env
  local fl="-DUPSTREAM -DCONFIG_HAVE_EFFICIENT_UNALIGNED_ACCESS=1 -DCONFIG_64BIT=1 -include $E/upstream_extra.h -I$d/inc -I$E -I$t/patch/shimtest $(base) $2"
  ( cd "$t"
    for u in $UNITS; do $CL $fl -c "$u" -o "$d/$(basename "$u" .c).o"; done
    $CL $fl -Dcalloc=drv_calloc -Dfree=drv_free -c "$H/kenv/kshim.c" -o "$d/kshim.o"
    $CL $fl -Dget_random_bytes=k_table_random -c "$U/drivers/net/wireguard/peerlookup.c" -o "$d/peerlookup.o"
    $CL $fl -c "$U/lib/crypto/memneq.c" -o "$d/memneq.o"
    $CL $fl -c "$U/lib/crypto/utils.c" -o "$d/utils.o"
    $CL $2 -c "$H/kenv/krand.c" -o "$d/krand.o"
    $CL $fl -c "$H/drv_noise.c" -o "$d/drv_noise.o"
    $CL $fl ${DRV_FLAGS:-} -DKSIDE -DNO_SHIM_STATE -DNO_KEY_CHANGE -DSIDE_RUN=U_run -c "$H/drv.c" -o "$d/drv.o" )
  ld -r -o "$d/side.o" "$d"/*.o
  objcopy --keep-global-symbol=U_run "$d/side.o" "$d/side_l.o"
}
link() {   # link NAME "CFLAGS" "LINK FLAGS"
  local o=$OUT/out/$1
  $CL -g $2 $3 -c "$H/fuzz.c" -o "$o/fuzz.o"
  $CL -g $2 $3 "$o/fuzz.o" "$o/U/side_l.o" "$o/P/side_l.o" -o "$o/fuzz"
}
sidebuild() {  # sidebuild NAME UTREE PTREE "CFLAGS" [LINK]
  local n=$1 o=$OUT/out/$1 lk=${5:--fsanitize=fuzzer,address,undefined}; rm -rf "$o"; mkdir -p "$o"
  if [ -n "${SERIAL:-}" ]; then side "$CL" "$2" U "$o/U" "$4"; side "$CL" "$3" P "$o/P" "$4"
  else side "$CL" "$2" U "$o/U" "$4" & side "$CL" "$3" P "$o/P" "$4" & wait; fi
  link "$n" "$4" "$lk"
}
gccbuild() {
  local o=$OUT/out/$1; rm -rf "$o"; mkdir -p "$o"
  side gcc "$OUT/trees/orig" U "$o/U" "$2" & side gcc "$OUT/trees/patched" P "$o/P" "$2" & wait
  gcc -g -O2 -w -DSTANDALONE -c "$H/fuzz.c" -o "$o/fuzz_s.o"
  gcc $(echo "$2" | grep -o -- '-fsanitize=[a-z,]*' | head -1) "$o/fuzz_s.o" "$o/U/side_l.o" "$o/P/side_l.o" -o "$o/replay"
}
sidec() {  # the patched side as the verified configuration compiles it (ccomp, or its libc)
  local d=$1 t=$OUT/trees/patched cc=${CCOMP:-ccomp}; mkdir -p "$d"
  local fl="-O -fall -w -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -I$H -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1"
  ( cd "$t"
    for u in $UNITS; do $cc $fl -c "$u" -o "$d/$(basename "$u" .c).o"; done
    $cc $fl -Dcalloc=drv_calloc -Dfree=drv_free -c patch/wg_shim.c -o "$d/wg_shim.o"
    $cc $fl -c "$H/drv_noise.c" -o "$d/drv_noise.o"
    $cc $fl ${DRV_FLAGS:-} -DSIDE_RUN=P_run -c "$H/drv.c" -o "$d/drv.o" )
  ld -r -o "$d/side.o" "$d"/*.o
  objcopy --keep-global-symbol=P_run "$d/side.o" "$d/side_l.o"
}
cmd=${1:-}; [ $# -gt 0 ] && shift
case $cmd in
  build)
    trees; T=$OUT/trees
    sidebuild f1 "$T/orig" "$T/patched" "-O1 $SAN $KF"
    sidebuild f2 "$T/orig" "$T/patched" "-O2 $SAN"
    sidebuild f3 "$T/orig" "$T/patched" "-O3 -fsanitize=fuzzer-no-link $KF" -fsanitize=fuzzer
    sidebuild f4 "$T/orig" "$T/patched" "-O3 -fsanitize=fuzzer-no-link" -fsanitize=fuzzer
    if [ "$LANE" = c2c3 ]; then
      sidebuild sm1 "$T/orig" "$T/small1" "-O1 $SAN $KF"
      sidebuild sm2 "$T/orig" "$T/small2" "-O1 $SAN $KF"
    else
      "$0" k1
    fi
    gccbuild g3 "-O3 $KF"; gccbuild g3p "-O3"
    gccbuild g2s "-O2 -fsanitize=address,undefined -fno-sanitize=alignment -fno-sanitize-recover=undefined $KF"
    o=$OUT/out/c1; rm -rf "$o"; mkdir -p "$o"
    side "$CL" "$T/orig" U "$o/U" "-O1 -fsanitize=fuzzer-no-link $KF"
    sidec "$o/P"
    link c1 "-O1 -fsanitize=fuzzer-no-link" -fsanitize=fuzzer
    o=$OUT/out/lc; rm -rf "$o"; mkdir -p "$o"
    side gcc "$T/orig" U "$o/U" "-O2 $KF"
    gcc -std=gnu11 -O1 -w -fno-builtin -fno-tree-loop-distribute-patterns -c "$T/patched/quickproof/libc/libc.c" -o "$o/libc.o"
    mkdir -p "$o/P"; cp "$o/libc.o" "$o/P/"
    side gcc "$T/patched" P "$o/P" "-O2 $KF"
    gcc -g -O2 -w -DSTANDALONE -c "$H/fuzz.c" -o "$o/fuzz_s.o"
    gcc "$o/fuzz_s.o" "$o/U/side_l.o" "$o/P/side_l.o" -o "$o/replay"
    echo "built in $OUT/out" ;;
  side-build) sidebuild "$@" ;;
  k1)
    T=$OUT/trees; o=$OUT/out/k1; rm -rf "$o"; mkdir -p "$o/P"
    sidek "$o/U" "-O1 $SAN $KF"
    side "$CL" "$T/patched" P "$o/P" "-O1 $SAN $KF -DNO_SHIM_STATE -DNO_KEY_CHANGE"
    link k1 "-O1 $SAN $KF" -fsanitize=fuzzer,address,undefined ;;
  fuzz)
    n=$1; t=$2; shift 2
    ASAN_OPTIONS=detect_leaks=0:abort_on_error=1 exec "$OUT/out/$n/fuzz" -max_len=3000 -len_control=50 -timeout=30 \
      -rss_limit_mb=4096 -max_total_time="$t" -print_final_stats=1 -reload=60 -artifact_prefix="$OUT/out/$n/crash-" "$@" \
      "$OUT/corpus" "$OUT/seeds" ;;
  replay)
    for n in g3 g3p g2s lc; do echo "$n: $(ASAN_OPTIONS=detect_leaks=0 "$OUT/out/$n/replay" "$OUT/corpus" "$OUT/seeds" 2>&1 | tail -1)"; done
    for n in f1 f2 f3 f4 c1 $([ "$LANE" = c2c3 ] && echo sm1 sm2 || echo k1); do echo "$n: $(ASAN_OPTIONS=detect_leaks=0 "$OUT/out/$n/fuzz" -runs=0 "$OUT/corpus" "$OUT/seeds" 2>&1 | tail -1)"; done ;;
  cov)
    tr=${1:-patched}; o=$OUT/out/cov; rm -rf "$o"; mkdir -p "$o"
    side "$CL" "$OUT/trees/orig" U "$o/U" "-O0"
    side "$CL" "$OUT/trees/$tr" P "$o/P" "-O0 -fprofile-instr-generate -fcoverage-mapping"
    $CL -g -DSTANDALONE -fprofile-instr-generate -fcoverage-mapping -c "$H/fuzz.c" -o "$o/fuzz_s.o"
    $CL -fprofile-instr-generate "$o/fuzz_s.o" "$o/U/side_l.o" "$o/P/side_l.o" -o "$o/replay"
    (cd "$o" && LLVM_PROFILE_FILE=$o/c.profraw ./replay "$OUT/corpus" "$OUT/seeds" | tail -1
     "$CLB/llvm-profdata" merge -o c.profdata c.profraw
     "$CLB/llvm-cov" export --format=lcov -instr-profile=c.profdata ./replay -object "$o/P/side_l.o" -ignore-filename-regex='difffuzz/drv' > cov.lcov || true)
    python3 "$H/covrep.py" "$OUT" "$tr" ;;
  mutants) LANE=$LANE DIFFFUZZ_OUT=$OUT DIFFFUZZ_SH=$H/difffuzz.sh exec python3 "$H/mutants.py" "$@" ;;
  *) sed -n 2,26p "$0"; exit 1 ;;
esac
