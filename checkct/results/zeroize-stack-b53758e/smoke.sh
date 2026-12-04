#!/usr/bin/env bash
# Smoke run before the cells (Linux build box, repository root): bash checkct/results/zeroize-stack-b53758e/smoke.sh
# 1. Checks src/, Cargo.toml and Cargo.lock of the snapshot against src-b53758e.sha256 (the final src, from git).
# 2. Builds the ZEROIZE=1 driver for x86_64 with the checkct nightly and with rustc 1.95.0 (as nearcore-exact-novec does)
#    with the compiler output visible (run-select.sh discards it).
# 3. Runs a few probes with a short timeout in both zeroize profiles: the api wrappers (`sk_is_well_formed_44`,
#    `signing_key_44`, `signing_key_87`, through src/api_cleared.rs and zeroize_stack), the src/wipe.rs probes and shake_wipe.
set -o pipefail
S=$HOME/rx/scratch/zstack5/smoke
R=checkct/results/zeroize-stack-b53758e
X86=x86_64-unknown-linux-gnu
echo "smoke start $(date '+%Y-%m-%d %H:%M:%S')"
sha256sum -c --strict --quiet "$R/src-b53758e.sha256" || { echo "SRC != b53758e"; exit 1; }
n=$(find src -type f | wc -l); [ "$n" = "$(grep -c ' src/' "$R/src-b53758e.sha256")" ] || { echo "SRC FILE COUNT $n differs"; exit 1; }
echo "src/, Cargo.toml, Cargo.lock = b53758e ($n files under src/)"
rm -rf "$S" && mkdir -p "$S" || exit 1
for tc in nightly-2026-10-06 1.95.0; do
  docker run --rm --name zstack-5-smokebuild --memory 16g --memory-swap 16g --cpus 8 -e TC=$tc -v "$PWD":/src:ro ct-binsec bash -c '
    mkdir /home/opam/w && cp -r /src/src /src/checkct /src/Cargo.toml /home/opam/w/ && rm -rf /home/opam/w/checkct/target &&
    cd /home/opam/w/checkct && eval $(opam env) &&
    printf "[toolchain]\nchannel = \"%s\"\nprofile = \"minimal\"\ncomponents = [\"rust-src\"]\n" "$TC" > rust-toolchain.toml &&
    zv=$(grep -A1 "^name = \"zeroize\"\$" /src/Cargo.lock | sed -n "s/^version = \"\\(.*\\)\"\$/\\1/p" | head -1) &&
    sed -i "s/^\\[dependencies\\]\$/[dependencies]\nzeroize = { version = \"=$zv\", default-features = false, optional = true }/; s/^experiments = \\[\\]\$/experiments = []\nzeroize = [\"dep:zeroize\"]\ndefault = [\"zeroize\"]/" driver/Cargo.toml &&
    echo "== build $TC zeroize =$zv" && rustc -V &&
    RUSTC_BOOTSTRAP=1 cargo build --release -p driver --target x86_64-unknown-linux-gnu 2>&1 | grep -vE "^ *(Compiling|Downloaded|Downloading|Updating|Locking|Adding)" | tail -40
    echo "build exit ${PIPESTATUS[0]}"' 2>&1 | sed "s|$HOME|~|g"
done
ONLY='__(sk_is_well_formed_44|signing_key_44|signing_key_87|shake_wipe|zeroize_u8_8|wipe_bytes_8|wipe_bytes_66|wipe_poly|wipe_vec_8|wipe_hint_8)$'
for prof in "" nearcore-exact-novec; do
  l=${prof:-default}
  PROFILE=$prof ZEROIZE=1 ONLY="$ONLY" TARGETS=$X86 JOBS=10 TIMEOUT=900 CT_MEMORY=32g CT_CPUS=12 NAME=zstack-5-smoke-$l \
    OUT="$S/out-$l" bash checkct/run-select.sh > "$S/$l.log" 2>&1
  echo "== $l: run-select exit $?"
  grep -E '^(selected|zeroize|driver \.comment|done )' "$S/$l.log"
  awk '/^Summary:/{f=1} f' "$S/$l.log" | grep -vE '^      (sha256|note)' | head -80
  # Is zeroize_stack called from the wrapper probes?
  objdump -d --no-show-raw-insn "$S/out-$l/$X86.driver" | awk '
    /^[0-9a-f]+ <.*>:$/ { fn=$0; sub(/^[0-9a-f]+ </,"",fn); sub(/>:$/,"",fn); want=(fn ~ /sk_is_well_formed_44|signing_key_44|signing_key_87|zeroize_stack/); if (want) print fn; next }
    want && /call/ { t=$0; sub(/.*call[q]? +/,"",t); sub(/^[0-9a-f]+ /,"",t); if (!seen[fn SUBSEP t]++) print "    calls " t }'
done 2>&1 | sed "s|$HOME|~|g"
echo "== containers named zstack-5 still present: $(docker ps -a --filter name=zstack-5 --format '{{.Names}}' | tr '\n' ' ')"
echo "SMOKE END $(date '+%Y-%m-%d %H:%M:%S')"
