#!/usr/bin/env bash
# patch/tests/limitscheck.sh: P18.  `enum limits` of messages.h has become macros.  Each constant must have
# the value AND the type of the enumerator it replaces, as gcc gives them: the enumerators come from the pinned upstream
# messages.h (renamed K_*), the macros from this repository's.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
PROJ=$(cd "$HERE/../.." && pwd)
U=$("$PROJ/patch/upstream.sh")
W=$(mktemp -d "${TMPDIR:-/tmp}/wg-limits.XXXXXX"); trap 'rm -rf "$W"' EXIT
python3 - "$U/drivers/net/wireguard/messages.h" "$W" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
a = s.index('enum limits {\n'); b = s.index('};\n', a) + 3
body = s[a:b]
names = re.findall(r'^\t(\w+) = ', body, re.M)
assert len(names) == 13, names
for n in names:
    body = re.sub(r'\b%s\b' % n, 'K_' + n, body)
body = body.replace('enum limits', 'enum k_limits')
c = '#include "quickproof_kernel.h"\n#include "messages.h"\n#include <stdio.h>\n' + body
c += '#define SAME(a, b) (__builtin_types_compatible_p(__typeof__(a), __typeof__(b)) && sizeof(a) == sizeof(b) && (a) == (b))\n'
c += 'int main(void)\n{\n\tint bad = 0;\n'
for n in names:
    c += '\tif (SAME(%s, K_%s)) printf("%s: %%lu, same value and type\\n", (unsigned long)%s); else { printf("%s: DIFFERENT\\n"); bad = 1; }\n' % (n, n, n, n, n)
c += '\treturn bad;\n}\n'
open(sys.argv[2] + '/t.c', 'w').write(c)
PY
cd "$PROJ"
gcc -std=gnu11 -O0 -w -Ipatch/include -Idrivers/net/wireguard -Iinclude -Iquickproof/include "$W/t.c" -o "$W/t"
"$W/t"
echo "limitscheck.sh: the 13 constants have the value and type of upstream's enumerators"
