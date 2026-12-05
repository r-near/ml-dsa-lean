#!/usr/bin/env bash
# Box job (expanda-v2-S-walk): static-bound.sh and lone.sh on this tree; with RUNSH=1 (default) also tools/stack/run.sh on
# this tree and on the b3a6444 tree (this tree with to-b3a6444.patch applied, in a scratch copy). Logs go to
# tools/stack/clear/logs/ in the job snapshot (TAG= names them).
set -o pipefail
cd "$(dirname "$0")/../../../.."
L=tools/stack/clear/logs; T=${TAG:-pass1}
echo "host rustc: $(rustc -V)"; echo "nproc: $(nproc)"; uptime
sha256sum src/*.rs
rc=0
bash tools/stack/clear/static-bound.sh > $L/static-linux-$T.log 2>&1; s=$?; [ $s = 0 ] || rc=1
echo "static-bound.sh exit $s: $(tail -1 $L/static-linux-$T.log)"
bash tools/stack/clear/lone.sh > $L/lone-linux-$T.log 2>&1; s=$?; [ $s = 0 ] || rc=1
echo "lone.sh exit $s: $(tail -1 $L/lone-linux-$T.log)"
copy_out() { # from-dir to-dir
  mkdir -p "$2"
  for v in default lto; do mkdir -p "$2/$v"; cp "$1/$v"/*.report.md "$1/$v"/dynamic*.txt "$2/$v/" 2>/dev/null; done
  cp "$1/dynamic-debug.txt" "$1/allocas.md" "$2/" 2>/dev/null
}
if [ "${RUNSH:-1}" = 1 ]; then
  bash tools/stack/run.sh > $L/run-new.log 2>&1; s=$?; [ $s = 0 ] || rc=1
  echo "run.sh new exit $s, $(wc -l < $L/run-new.log) lines"
  copy_out tools/stack/out $L/run-new-out
  O=$HOME/rx/scratch/expanda-v2-S-walk/old
  rm -rf "$O" && mkdir -p "$O" && tar --exclude=./target --exclude=./lean --exclude=./checkct --exclude=./bench --exclude=./tools/stack/out -cf - . | tar -xf - -C "$O"
  ( cd "$O" && patch -p1 < tools/stack/clear/logs/to-b3a6444.patch > /dev/null && sha256sum src/*.rs && bash tools/stack/run.sh ) > $L/run-old.log 2>&1; s=$?; [ $s = 0 ] || rc=1
  echo "run.sh old exit $s, $(wc -l < $L/run-old.log) lines"
  copy_out "$O/tools/stack/out" $L/run-old-out
fi
echo "BOX-WALK DONE rc=$rc"
