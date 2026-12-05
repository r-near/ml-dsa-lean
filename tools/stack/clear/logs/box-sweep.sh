#!/usr/bin/env bash
# Box job (expanda-v2-S-sweep): the whole Linux sweep.sh matrix; log to tools/stack/clear/logs/sweep-linux-$TAG.log.
set -o pipefail
cd "$(dirname "$0")/../../../.."
L=tools/stack/clear/logs; T=${TAG:-pass1}
echo "host rustc: $(rustc -V)"; echo "nproc: $(nproc)"; uptime
sha256sum src/*.rs
bash tools/stack/clear/sweep.sh > $L/sweep-linux-$T.log 2>&1; rc=$?
grep -E "^cell |^SWEEP" $L/sweep-linux-$T.log
echo "BOX-SWEEP DONE rc=$rc"
