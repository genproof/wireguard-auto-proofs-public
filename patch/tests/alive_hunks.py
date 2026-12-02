#!/usr/bin/env python3
"""patch/tests/alive_hunks.py ORIG_TREE PATCHED_TREE WORK: Alive2 on the data rewrites that machine code does not settle.

ORIG_TREE and PATCHED_TREE come from patch/tree.sh.  Each hunk's own text is cut out of both trees into small functions
whose inputs are all defined values, so that Alive2 sees the hunk and not its surroundings (with a pointer to a context it
reports that the target loads a whole word where the source copies one byte, which only an undersized or poisoned
object could notice):
  P11, P12  memcpy + le32_to_cpu_array and memcpy(v, ctx->h, 32) against the loads, for aligned and unaligned data;
  P13       the output of blake2s_final for every outlen from 0 to 32 (the kernel's documentation allows no more);
  P21       fe_copy, fe_copy_lt, fe_0, fe_1 in the shapes of their five call sites: distinct local objects (also h == f).
Needs $CLANG (with llvm) and $ALIVE (alive-tv).  Every function must be reported correct.
"""
import os
import re
import subprocess
import sys

orig, patched, work = sys.argv[1:4]
CL = os.environ.get('CLANG', 'clang')
ALIVE = os.environ.get('ALIVE', 'alive-tv')
os.makedirs(work, exist_ok=True)
FLAGS = ('-std=gnu11 -O2 -w -g0 -S -emit-llvm -fno-strict-aliasing -fwrapv -fno-delete-null-pointer-checks '
         '-fno-vectorize -fno-slp-vectorize -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include '
         '-DCONFIG_CRYPTO_LIB_POLY1305_RSIZE=1').split()
HEAD = '#include "quickproof_kernel.h"\n#include <crypto/blake2s.h>\n'


def p11(t):
    b = open(t + '/lib/crypto/blake2s.c').read()
    first = '\t\tblake2s_increment_counter(ctx, inc);\n'
    body = b[b.index(first) + len(first):b.index('\t\tv[ 8] = BLAKE2S_IV0;')]
    args = ', '.join('u32 a%d' % k for k in range(16)) + ', ' + ', '.join('u32 h%d' % k for k in range(8))
    sets = ''.join('\t((u32 *)buf)[%d] = a%d;\n' % (k, k) for k in range(16))
    sets += ''.join('\tctx->h[%d] = h%d;\n' % (k, k) for k in range(8))
    outs = '\tfor (i = 0; i < 16; i++)\n\t\tout[i] = m[i];\n\tfor (i = 0; i < 8; i++)\n\t\tout[16 + i] = v[i];\n'
    s = HEAD
    for name, off in (('p11_aligned', 0), ('p11_unaligned', 1)):
        s += ('void %s(u32 *out, %s)\n{\n\tstruct blake2s_ctx c, *ctx = &c;\n\tu8 buf[68] __attribute__((aligned(4)));\n'
              '\tconst u8 *data = buf + %d;\n\tu32 m[16], v[16];\n\tint i;\n%s\tbuf[64] = 0;\n' % (name, args, off, sets))
        s += body + outs + '}\n'
    return s


def p13(t):
    b = open(t + '/lib/crypto/blake2s.c').read()
    first = 'blake2s_compress(ctx, ctx->buf, 1, ctx->buflen);\n'
    body = b[b.index(first) + len(first):b.index('\tmemzero_explicit(ctx, sizeof(*ctx));')]
    decl = '\tunsigned int i;\n' if 'QUICKPROOF P13' in b else ''
    args = ', '.join('u32 a%d' % k for k in range(8))
    sets = ''.join('\tc.h[%d] = a%d;\n' % (k, k) for k in range(8))
    s = HEAD
    for n in range(33):
        s += 'void p13_%d(u8 *out, %s)\n{\n%s\tstruct blake2s_ctx c, *ctx = &c;\n%s' % (n, args, decl, sets)
        s += body.replace('ctx->outlen', str(n)) + '}\n'
    return s


def p21(t):
    f = open(t + '/lib/crypto/curve25519-fiat32.c').read()
    s = '#include "quickproof_kernel.h"\n'
    s += re.search(r'typedef struct fe \{.*?\} fe;\s*', f, re.S).group(0)
    s += re.search(r'typedef struct fe_loose \{.*?\} fe_loose;\s*', f, re.S).group(0)
    for name in ('fe_copy', 'fe_copy_lt', 'fe_0', 'fe_1'):
        s += re.search(r'static __always_inline void %s\(.*?\n\}\n' % name, f, re.S).group(0)
    args = ', '.join('u32 a%d' % k for k in range(10))
    sets = ''.join('a.v[%d] = a%d; ' % (k, k) for k in range(10))
    out = 'for (i = 0; i < 10; i++) out[i] = %s.v[i];'
    s += 'void p21_copy(u32 *out, %s) { fe a, b; int i; %s fe_copy(&b, &a); %s }\n' % (args, sets, out % 'b')
    s += 'void p21_copy_same(u32 *out, %s) { fe a; int i; %s fe_copy(&a, &a); %s }\n' % (args, sets, out % 'a')
    s += 'void p21_copy_lt(u32 *out, %s) { fe a; fe_loose b; int i; %s fe_copy_lt(&b, &a); %s }\n' % (args, sets, out % 'b')
    s += 'void p21_0(u32 *out) { fe a; int i; fe_0(&a); %s }\n' % (out % 'a')
    s += 'void p21_1(u32 *out) { fe a; int i; fe_1(&a); %s }\n' % (out % 'a')
    return s


bad = 0
for name, gen, unroll, count in (('p11', p11, 17, 2), ('p13', p13, 34, 33), ('p21', p21, 11, 5)):
    for side, tree in (('orig', orig), ('patched', patched)):
        c = '%s/%s.%s.c' % (work, side, name)
        open(c, 'w').write(gen(tree))
        subprocess.run([CL] + FLAGS + ['-c', c, '-o', c[:-1] + 'll'], cwd=tree, check=True)
    r = subprocess.run([ALIVE, '--disable-undef-input', '--smt-to=120000', '--src-unroll=%d' % unroll,
                        '--tgt-unroll=%d' % unroll, '%s/orig.%s.ll' % (work, name), '%s/patched.%s.ll' % (work, name)],
                       capture_output=True, text=True)
    ok = r.stdout.count('Transformation seems to be correct!')
    print('%s: %d of %d functions correct' % (name, ok, count))
    if ok != count:
        bad = 1
sys.exit(bad)
