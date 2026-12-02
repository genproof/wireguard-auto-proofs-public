#!/usr/bin/env bash
# patch/tests/interpcheck.sh [SECONDS]: patch/tests/interpcheck.c under CompCert's reference interpreter, then the spec
# hs_matching_keys, the shortest run that reaches tai64n_now and the rest of the handshake.  "no stop" with 0 skipped means no
# stuck state in that run; a skipped run ran out of time and says nothing.
set -euo pipefail
R=$(cd "$(dirname "$0")/../.." && pwd); cd "$R"
export GP_INTERP_TIMEOUT=${1:-1800}
quickproof/tools/interp.sh quickproof.conf patch/tests/interpcheck.c 1 1
quickproof/tools/interp.sh quickproof.conf harness/hs_matching_keys.c 1 1
