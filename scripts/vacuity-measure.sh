#!/usr/bin/env bash
# Measurement wrapper for the vacuity gates (bench/results/2026-12-08-vacuity-audit.md, "CI gates"): run a command inside a
# `docker run --memory 16g --memory-swap 16g --cpus 4` container (the free runner's shape) and print one line with its wall
# time, the max RSS of its largest process (GNU time), the container's cgroup memory.peak (which includes page cache, so it
# sits near the cap on a long run), the largest anonymous memory sampled every 2 s from memory.stat, and the oom_kill count
# from memory.events.
# Usage (inside the container): scripts/vacuity-measure.sh LABEL CMD ...
set -uo pipefail
label="$1"; shift
tmp="$(mktemp -d)"
cg=/sys/fs/cgroup
( m=0; while sleep 2; do a=$(awk '$1=="anon"{print $2}' "$cg/memory.stat" 2>/dev/null || echo 0); if [ "${a:-0}" -gt "$m" ]; then m=$a; echo "$m" > "$tmp/anon"; fi; done ) &
sampler=$!
echo "MEASURE $label: start $(date -u +%FT%TZ), load $(cut -d' ' -f1-3 /proc/loadavg)"
t0=$(date +%s)
/usr/bin/time -v -o "$tmp/time" "$@"
rc=$?
t1=$(date +%s)
kill "$sampler" 2>/dev/null
rss=$(awk -F': ' '/Maximum resident set size/{print $2}' "$tmp/time")
peak=$(cat "$cg/memory.peak" 2>/dev/null || echo '?')
anon=$(cat "$tmp/anon" 2>/dev/null || echo 0)
oom=$(awk '$1=="oom_kill"{print $2}' "$cg/memory.events" 2>/dev/null || echo '?')
echo "MEASURE $label: exit $rc, wall $((t1 - t0)) s, max RSS $((rss / 1024)) MB, cgroup memory.peak $((${peak:-0} / 1048576)) MB, anon peak $((anon / 1048576)) MB (2 s samples), oom_kill $oom, load at end $(cut -d' ' -f1-3 /proc/loadavg)"
rm -rf "$tmp"
exit $rc
