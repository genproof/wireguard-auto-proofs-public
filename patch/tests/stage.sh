#!/usr/bin/env bash
# patch/tests/stage.sh OUT c1|c2|c3: a tree of that stage, in patch/tree.sh's layout, for the comparisons.  C3 is this branch.  C2
# is the code and the shim of the branch patch1-vst-compat ($C2_REF to name another ref).  C1 is upstream's code, on C2's shim,
# as the code cannot be built outside the kernel on anything else; what the shim stands for is compared separately, against the
# kernel's own text.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd)
OUT=${1:?usage: patch/tests/stage.sh OUT c1|c2|c3}; S=${2:?usage: patch/tests/stage.sh OUT c1|c2|c3}
C2=${C2_REF:-$(git -C "$R" rev-parse --verify -q patch1-vst-compat || git -C "$R" rev-parse --verify -q origin/patch1-vst-compat)}
case $S in
  c1) "$R/patch/tree.sh" "$OUT" --orig >/dev/null
      git -C "$R" archive "$C2" patch/wg_shim.c patch/include | tar x -C "$OUT" ;;
  c2) "$R/patch/tree.sh" "$OUT" >/dev/null
      git -C "$R" archive "$C2" drivers lib include patch/wg_shim.c patch/include patch/counter_validate.c | tar x -C "$OUT" ;;
  c3) "$R/patch/tree.sh" "$OUT" >/dev/null ;;
  *) echo "patch/tests/stage.sh: stage $S?" >&2; exit 1 ;;
esac
echo "$OUT"
