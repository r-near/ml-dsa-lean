#!/usr/bin/env bash
# The instructions of FUNCTION in DRIVER from its last instruction attributed to SAMPLING_LINE_RE onward to its first ret,
# each with the source line objdump attributes it to (paths shortened to crate/file:line).
#   bash wipe-code.sh DRIVER FUNCTION LOOP_LINE_RE
set -o pipefail
objdump -d -l -C --no-show-raw-insn -M att "$1" | awk -v fn="<$2>:" -v loop="$3" '
  index($0, fn) && /^[0-9a-f]+ </ { inf=1; next }
  inf && /^[0-9a-f]+ </ { inf=0 }
  !inf { next }
  /^\/.*:[0-9]+/ { s=$0; sub(/ \(discriminator.*/, "", s); n=split(s, p, "/"); src=(p[n-2]=="src" ? p[n-3] "/" : p[n-1] "/") p[n]; next }
  /^ +[0-9a-f]+:/ { line[++k]=src "\t" $0; if (src ~ loop) last=k }
  END { for (i=last+1; i<=k; i++) { print line[i]; if (line[i] ~ /\tret/) break } }'
