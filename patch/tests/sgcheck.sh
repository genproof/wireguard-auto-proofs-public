#!/usr/bin/env bash
# patch/tests/sgcheck.sh [SCRIPTS]: the kernel's lib/scatterlist.c and include/linux/scatterlist.h, the functions the
# port in patch/wg_shim.c stands for, cut out verbatim and given a page array for struct page, against the port, on the same
# pseudo-random layouts (zero-length entries, offsets past a page, chained lists, partial consumption, skips, copies in both
# directions).  Two controls, the page bound taken out of sg_miter_get_next_page and a WARN_ON that does not count, must be seen.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)/sgcheck
R=$(cd "$HERE/../../.." && pwd)
U=$("$R/patch/upstream.sh")
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-sg.XXXXXX"); trap 'rm -rf "$W"' EXIT
python3 - "$U" "$W/k.c" <<'PY'
import re, sys
u, o = sys.argv[1:]
h = open(u + '/include/linux/scatterlist.h').read()
c = open(u + '/lib/scatterlist.c').read()
def fn(src, name):
    m = re.search(r'^(?:static inline |static )?[a-z_]+[a-z_ ]*\*?\s*\b' + re.escape(name) + r'\([^;{]*\)\n\{', src, re.M)
    if not m: sys.exit('sgcheck: %s not found' % name)
    i = m.end(); d = 1
    while d:
        d += (src[i] == '{') - (src[i] == '}'); i += 1
    return src[m.start():i] + '\n\n'
def st(src, name):
    a = src.index('struct %s {' % name); b = src.index('};\n', a) + 3
    return src[a:b] + '\n'
p = '''#include <stdbool.h>
#include <stddef.h>
#include <string.h>
typedef unsigned char u8;
typedef unsigned long long dma_addr_t;
typedef long off_t;
#define PAGE_SHIFT 12
#define PAGE_SIZE (1UL << PAGE_SHIFT)
#define PAGE_ALIGN(x) (((x) + PAGE_SIZE - 1) & ~(PAGE_SIZE - 1))
struct page { u8 b[4096]; };
#define nth_page(p, n) ((p) + (n))
#define kmap_atomic(p) ((void *)(p))
#define kmap_local_page(p) ((void *)(p))
#define kmap(p) ((void *)(p))
#define kunmap_atomic(a) do { } while (0)
#define kunmap_local(a) do { } while (0)
#define kunmap(p) do { } while (0)
#define flush_dcache_page(p) do { } while (0)
#define pagefault_disabled() 1
#define unlikely(x) (x)
#define likely(x) (x)
#define BUG_ON(x) do { } while (0)
#define VM_WARN_ON_ONCE(x) do { } while (0)
#define min_t(t, a, b) ((t)(a) < (t)(b) ? (t)(a) : (t)(b))
#define min(a, b) ((a) < (b) ? (a) : (b))
unsigned long K_warnings;
#define WARN_ON(x) ({ int _c = !!(x); if (_c) K_warnings++; _c; })
#define WARN_ON_ONCE(x) ({ static int _d; int _c = !!(x); if (_c && !_d) { _d = 1; K_warnings++; } _c; })
#define SG_CHAIN 0x01UL
#define SG_END 0x02UL
#define SG_PAGE_LINK_MASK (SG_CHAIN | SG_END)
'''
p += ''.join(re.findall(r'^#define SG_MITER_\w+.*\n', h, re.M)) + '\n'
for s in ('scatterlist', 'sg_page_iter', 'sg_mapping_iter'):
    p += st(h, s)
p += '#define sg_is_chain_ok 1\n'
for f in ('__sg_flags', 'sg_is_chain', 'sg_is_last', 'sg_chain_ptr', 'sg_next', 'sg_assign_page', 'sg_set_page', 'sg_page', '__sg_chain', 'sg_chain', 'sg_mark_end', 'sg_page_iter_page'):
    p += fn(h, f)
for f in ('sg_nents', '__sg_page_iter_start', 'sg_page_count', '__sg_page_iter_next', 'sg_miter_start', 'sg_miter_get_next_page', 'sg_miter_skip', 'sg_miter_next', 'sg_miter_stop', 'sg_copy_buffer'):
    p += fn(c, f)
p = re.sub(r'\bvoid sg_miter_stop\(struct sg_mapping_iter \*miter\);', '', p)
open(o, 'w').write('struct sg_mapping_iter; void sg_miter_stop(struct sg_mapping_iter *miter);\n' + p)
PY
INC=(-Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1)
echo 'unsigned char nondet_u8(void){return 0;} unsigned nondet_u32(void){return 0;} unsigned long nondet_size(void){return 0;} void nondet_bytes(unsigned char *b, unsigned long n){}' > "$W/nd.c"
echo 'extern unsigned long wg_shim_warnings; unsigned long P_warnings(void) { return wg_shim_warnings; }' > "$W/pw.c"
keep() { local o=$1; shift; ld -r -o "$o.o" "$@"; objcopy --keep-global-symbol=K_run --keep-global-symbol=K_warnings --keep-global-symbol=P_run --keep-global-symbol=P_warnings "$o.o" "$o.l.o"; }
gcc -std=gnu11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=undefined -DKSIDE -DSIDE=K_ -include "$W/k.c" -c "$HERE/side.c" -o "$W/kside.o"
keep "$W/K" "$W/kside.o"
build() {   # build TREE NAME: the port's side and the program
  ( cd "$1"
    gcc -std=gnu11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=undefined "${INC[@]}" -DSIDE=P_ -c "$HERE/side.c" -o "$W/$2.side.o"
    gcc -std=gnu11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=undefined "${INC[@]}" -c patch/wg_shim.c -o "$W/$2.shim.o"
    gcc -std=gnu11 -O1 -g -w -c "$W/pw.c" -o "$W/$2.pw.o" )
  keep "$W/$2" "$W/$2.side.o" "$W/$2.shim.o" "$W/$2.pw.o"
  gcc -std=gnu11 -O1 -g -w -fsanitize=address,undefined "$HERE/main.c" "$W/nd.c" "$W/K.l.o" "$W/$2.l.o" -o "$W/$2.t"
}
"$R/patch/tree.sh" "$W/tree" >/dev/null
build "$W/tree" P
ASAN_OPTIONS=detect_leaks=0 "$W/P.t" "${1:-300000}"
control() {   # control NAME OLD NEW: a wrong port must be seen
  "$R/patch/tree.sh" "$W/tree2" >/dev/null
  python3 - "$W/tree2/patch/wg_shim.c" "$2" "$3" <<'PY'
import sys
p, old, new = sys.argv[1:]
old = old.replace('\\n', '\n').replace('\\t', '\t'); new = new.replace('\\n', '\n').replace('\\t', '\t')
s = open(p).read()
assert s.count(old) == 1
open(p, 'w').write(s.replace(old, new))
PY
  build "$W/tree2" "$1"
  if ASAN_OPTIONS=detect_leaks=0 "$W/$1.t" 20000 > "$W/ctl.txt" 2>&1; then echo "control $1: a wrong port is not seen"; exit 1
  else echo "control $1: $(grep -am1 -E 'DIFFERENT|ERROR|runtime error' "$W/ctl.txt" | cut -c1-90)"; fi
  rm -rf "$W/tree2"
}
control C1 'PAGE_SIZE - miter->__offset);' 'PAGE_SIZE);'
control C2 'int wg_shim_warn(void)\n{\n\twg_shim_warnings++;\n' 'int wg_shim_warn(void)\n{\n'
