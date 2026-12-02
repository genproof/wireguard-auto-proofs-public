#!/usr/bin/env python3
"""patch/tests/machinecode.py trees | targets | objs UP_BUILD PATCHED_BUILD: the per-function machine code of upstream and of
this repository (patch/LEDGER.md).  Disassembly with addresses normalised, one line per function that differs, then totals.
  trees    both sides against the shim, gcc and $CLANG, -O2 and -O3, with and without the kernel's flags;
  targets  $CLANG -O3 with the kernel's flags for i386, armv7, aarch64 and two big-endian targets, in a copy of the trees with
           the shim's BITS_PER_LONG and byte order adapted; compiled only, nothing runs;
  objs     the objects of two kernel build directories, as patch/tests/kunit_uml.sh leaves them."""
import os
import re
import shutil
import subprocess
import sys
import tempfile

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CL = os.environ.get('CLANG', 'clang')
STAGES = os.environ.get('STAGES', 'c1 c2').split()   # the two trees to compare
OBJDUMP = os.path.join(os.path.dirname(shutil.which(CL) or CL), 'llvm-objdump')
UNITS = ('drivers/net/wireguard/noise.c drivers/net/wireguard/cookie.c patch/counter_validate.c lib/crypto/blake2s.c '
         'lib/crypto/chacha.c lib/crypto/chacha-block-generic.c lib/crypto/poly1305.c lib/crypto/poly1305-donna32.c '
         'lib/crypto/chacha20poly1305.c lib/crypto/curve25519.c lib/crypto/curve25519-fiat32.c').split()
INC = '-Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include -DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1'.split()
KF = '-fno-strict-aliasing -fwrapv -fno-delete-null-pointer-checks'.split()
BASE = '-std=gnu11 -DNDEBUG -g0 -w -ffunction-sections -fno-asynchronous-unwind-tables -fno-stack-protector'.split()
KOBJS = ('drivers/net/wireguard/noise.o drivers/net/wireguard/cookie.o drivers/net/wireguard/receive.o drivers/net/wireguard/send.o '
         'lib/crypto/blake2s.o lib/crypto/chacha.o lib/crypto/chacha-block-generic.o lib/crypto/poly1305.o '
         'lib/crypto/poly1305-donna32.o lib/crypto/chacha20poly1305.o lib/crypto/curve25519.o lib/crypto/curve25519-fiat32.o').split()


def funcs(obj, objdump='objdump'):
    t = subprocess.run([objdump, '-dr', '--no-show-raw-insn', obj], capture_output=True, text=True).stdout
    res, cur = {}, None
    for line in t.splitlines():
        m = re.match(r'^[0-9a-f]+ <([^>]+)>:', line)
        if m:
            cur = m.group(1)
            res.setdefault(cur, [])
            continue
        m = re.match(r'^\s*[0-9a-f]+:\s*(.*)$', line)
        if cur is not None and m:
            s = re.sub(r'\s+', ' ', m.group(1).rstrip())
            s = re.sub(r'\b[0-9a-f]+ <([^>]+)>', r'<\1>', s)
            res[cur].append(re.sub(r'# [0-9a-f]+ <.*$', '', s))
    return res


def compare(pairs, label, objdump='objdump'):
    same = total = 0
    for a, b, unit in pairs:
        fa, fb = funcs(a, objdump), funcs(b, objdump)
        for n in sorted(set(fa) | set(fb)):
            total += 1
            if fa.get(n) == fb.get(n):
                same += 1
            else:
                print('%-14s %-24s %-44s %d/%d' % (label, unit, n, len(fa.get(n, [])), len(fb.get(n, []))))
    print('%-14s identical: %d of %d' % (label, same, total))


def trees(w):
    subprocess.run([R + '/patch/tests/stage.sh', w + '/orig', STAGES[0]], check=True, stdout=subprocess.DEVNULL)
    subprocess.run([R + '/patch/tests/stage.sh', w + '/patched', STAGES[1]], check=True, stdout=subprocess.DEVNULL)


def build(cc, flags, tree, unit, out):
    subprocess.run([cc] + flags + INC + ['-c', unit, '-o', out], cwd=tree, check=True)


def do_trees(w):
    trees(w)
    for name, cc, fl in (('gcc-O3', 'gcc', ['-O3']), ('gcc-O3-kernel', 'gcc', ['-O3'] + KF), ('gcc-O2-kernel', 'gcc', ['-O2'] + KF),
                         ('clang-O3', CL, ['-O3']), ('clang-O3-kernel', CL, ['-O3'] + KF), ('clang-O2-kernel', CL, ['-O2'] + KF)):
        pairs = []
        for u in UNITS + ['patch/wg_shim.c']:
            b = os.path.basename(u)[:-2]
            for t in ('orig', 'patched'):
                build(cc, BASE + fl, '%s/%s' % (w, t), u, '%s/%s.%s.o' % (w, t, b))
            pairs.append(('%s/orig.%s.o' % (w, b), '%s/patched.%s.o' % (w, b), b))
        compare(pairs, name)


def adapt(tree, big):
    p = tree + '/patch/include/quickproof_kernel.h'
    s = open(p).read().replace('#define BITS_PER_LONG 64', '#define BITS_PER_LONG (__SIZEOF_LONG__ * 8)')
    if big:
        s = s.replace('#define cpu_to_le32(x) ((u32)(x))\n#define le32_to_cpu(x) ((u32)(x))\n#define cpu_to_le64(x) ((u64)(x))\n',
                      '#define cpu_to_le32(x) __builtin_bswap32((u32)(x))\n#define le32_to_cpu(x) __builtin_bswap32((u32)(x))\n'
                      '#define cpu_to_le64(x) __builtin_bswap64((u64)(x))\n')
        s = s.replace('#define cpu_to_be32(x) quickproof_swab32((u32)(x))\n#define cpu_to_be64(x) quickproof_swab64((u64)(x))\n',
                      '#define cpu_to_be32(x) ((u32)(x))\n#define cpu_to_be64(x) ((u64)(x))\n')
        s = s.replace('#define htons(x) quickproof_swab16((u16)(x))', '#define htons(x) ((u16)(x))')
        s = s.replace('#define cpu_to_le32_array(buf, words) ((void)0)\n#define le32_to_cpu_array(buf, words) ((void)0)\n',
                      'static inline void cpu_to_le32_array(u32 *b, unsigned w) { while (w--) { *b = __builtin_bswap32(*b); b++; } }\n'
                      '#define le32_to_cpu_array cpu_to_le32_array\n')
    open(p, 'w').write(s)


def do_targets(w):
    trees(w)
    for t in ('orig', 'patched'):
        shutil.copytree('%s/%s' % (w, t), '%s/le.%s' % (w, t))
        shutil.copytree('%s/%s' % (w, t), '%s/be.%s' % (w, t))
        adapt('%s/le.%s' % (w, t), False)
        adapt('%s/be.%s' % (w, t), True)
    for name, target, kind in (('i386', 'i386-linux-gnu', 'le'), ('armv7', 'armv7-linux-gnueabihf', 'le'), ('aarch64', 'aarch64-linux-gnu', 'le'),
                               ('ppc64be', 'powerpc64-linux-gnu', 'be'), ('mips32be', 'mips-linux-gnu', 'be')):
        pairs = []
        for u in UNITS:
            b = os.path.basename(u)[:-2]
            for t in ('orig', 'patched'):
                build(CL, BASE + ['--target=' + target, '-O3', '-ffreestanding'] + KF, '%s/%s.%s' % (w, kind, t), u, '%s/%s.%s.o' % (w, t, b))
            pairs.append(('%s/orig.%s.o' % (w, b), '%s/patched.%s.o' % (w, b), b))
        compare(pairs, name, OBJDUMP)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else ''
    if mode == 'objs':
        up, pa = sys.argv[2:4]
        compare([(up + '/' + o, pa + '/' + o, os.path.basename(o)) for o in KOBJS], 'kernel objects')
        return
    if mode not in ('trees', 'targets'):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as w:
        (do_trees if mode == 'trees' else do_targets)(w)


main()
