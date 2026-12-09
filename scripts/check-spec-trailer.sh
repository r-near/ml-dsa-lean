#!/usr/bin/env bash
# Spec-Change trailer gate for pull requests: if a statement pin file (lean/statement-pins.txt, or
# lean/statement-pins-witness.txt once it is committed; scripts/statement-pin.sh) changed between BASE and HEAD (since their
# merge base), at least one commit of BASE..HEAD must carry a trailer
#   Spec-Change: initial | tightening | weakening | refactor
# and no commit of the range may carry a Spec-Change trailer with any other value. Trailers are read with
# `git interpret-trailers --parse` and matched exactly (key and value). A `weakening` needs the maintainer's explicit
# approval in review; this script cannot see reviews, so it prints a notice for it (and the pin file's diff, which
# scripts/statement-pin.sh prints with the new statement, is what the reviewer approves).
# A squash merge keeps the trailers only if the squashed message keeps them; the gate reads the pull request's own commits.
#
# Usage: scripts/check-spec-trailer.sh BASE HEAD     (run inside the repository; needs both commits, so fetch-depth: 0)
#        scripts/check-spec-trailer.sh --self-test   (temporary git repositories: pins changed without a trailer FAIL,
#                                                     a bad value FAIL, a valid trailer OK, pins unchanged OK)
# Verdict line: "SPEC TRAILER OK: ..." or "SPEC TRAILER FAIL: ..."; exit 0 only on OK.
set -euo pipefail
PINS=(lean/statement-pins.txt lean/statement-pins-witness.txt)
VALUES='initial|tightening|weakening|refactor'

check() {
  local base="$1" head="$2" c t changed bad=() good=()
  git rev-parse -q --verify "$base^{commit}" >/dev/null || { echo "SPEC TRAILER FAIL: base $base is not a commit here (fetch-depth: 0?)"; return 1; }
  git rev-parse -q --verify "$head^{commit}" >/dev/null || { echo "SPEC TRAILER FAIL: head $head is not a commit here (fetch-depth: 0?)"; return 1; }
  for c in $(git rev-list "$base..$head"); do
    while IFS= read -r t; do
      case "$t" in
        Spec-Change:*)
          if printf '%s\n' "$t" | grep -qxE "Spec-Change: ($VALUES)"; then good+=("${c:0:12} $t"); else bad+=("${c:0:12} $t"); fi ;;
      esac
    done < <(git log -1 --format=%B "$c" | git interpret-trailers --parse)
  done
  if [ "${#bad[@]}" -gt 0 ]; then
    printf '  %s\n' "${bad[@]}"
    echo "SPEC TRAILER FAIL: ${#bad[@]} Spec-Change trailer(s) with a value other than ${VALUES//|/, }"
    return 1
  fi
  if git diff --quiet "$base...$head" -- "${PINS[@]}"; then
    echo "SPEC TRAILER OK: ${PINS[*]} unchanged in $base...$head (${#good[@]} Spec-Change trailer(s) in the range)"
    return 0
  fi
  changed="$(git diff --name-only "$base...$head" -- "${PINS[@]}" | tr '\n' ' ')"; changed="${changed% }"
  if [ "${#good[@]}" -eq 0 ]; then
    echo "SPEC TRAILER FAIL: $changed changed in $base...$head, but no commit of $base..$head has a trailer Spec-Change: ${VALUES//|/, }"
    return 1
  fi
  printf '  %s\n' "${good[@]}"
  if printf '%s\n' "${good[@]}" | grep -q 'Spec-Change: weakening$'; then
    echo "NOTICE: a Spec-Change: weakening needs the maintainer's explicit approval in review"
  fi
  echo "SPEC TRAILER OK: $changed changed in $base...$head, with ${#good[@]} valid Spec-Change trailer(s)"
}

selftest() {
  local t rc=0 out base
  t="$(mktemp -d)"
  trap 'rm -rf "$t"' RETURN
  (
    cd "$t" && git init -q -b main . && git config user.name selftest && git config user.email selftest@example.invalid \
      && git config commit.gpgsign false && git config core.hooksPath "$t/.no-hooks" && mkdir -p lean && echo v1 > lean/statement-pins.txt && echo a > other.txt \
      && git add -A && git commit -q -m "base"
  )
  base="$(git -C "$t" rev-parse HEAD)"
  # case NAME WANT(OK|FAIL) MSG FILE CONTENT: a branch from base with one commit, then the check on base..branch.
  case_() {
    local name="$1" want="$2" msg="$3" file="$4" content="$5" r=0
    git -C "$t" checkout -q -B "$name" "$base"
    echo "$content" > "$t/$file"
    git -C "$t" add -A && git -C "$t" commit -q -m "$msg"
    out="$(cd "$t" && check "$base" "$name" 2>&1)" || r=$?
    local verdict; verdict="$(printf '%s\n' "$out" | grep -E '^SPEC TRAILER (OK|FAIL)' | tail -1)"
    if { [ "$want" = OK ] && [ "$r" -eq 0 ] && [[ "$verdict" == "SPEC TRAILER OK"* ]]; } \
       || { [ "$want" = FAIL ] && [ "$r" -ne 0 ] && [[ "$verdict" == "SPEC TRAILER FAIL"* ]]; }; then
      echo "ok ($name): want $want, got: $verdict"
    else
      echo "SELF-TEST FAIL ($name): want $want, exit $r, output:"; printf '%s\n' "$out"; rc=1
    fi
  }
  case_ no-trailer FAIL $'change the pins\n\nNo trailer here.' lean/statement-pins.txt v2
  case_ witness-no-trailer FAIL $'add the witness pins\n\nNo trailer here.' lean/statement-pins-witness.txt w1
  case_ bad-value FAIL $'change the pins\n\nSpec-Change: loosening' lean/statement-pins.txt v2
  case_ bad-case FAIL $'change the pins\n\nSpec-Change: Initial' lean/statement-pins.txt v2
  case_ in-body FAIL $'change the pins\n\nSpec-Change: initial\n\nnot the last paragraph, so not a trailer' lean/statement-pins.txt v2
  case_ bad-value-elsewhere FAIL $'touch another file\n\nSpec-Change: maybe' other.txt b
  case_ valid OK $'change the pins\n\nSpec-Change: tightening' lean/statement-pins.txt v2
  case_ valid-weakening OK $'change the pins\n\nSpec-Change: weakening\nReviewed-by: someone' lean/statement-pins.txt v2
  case_ unchanged OK $'touch another file' other.txt b
  [ "$rc" -eq 0 ] && echo "SPEC TRAILER SELF-TEST OK: pins (default or witness) changed without a trailer, a bad value (with or without a pin change), a wrong-case value and a trailer outside the last paragraph fail; valid trailers and unchanged pins pass"
  [ "$rc" -eq 0 ] || echo "SPEC TRAILER SELF-TEST FAIL"
  return "$rc"
}

case "${1:-}" in
  --self-test) selftest ;;
  -h|--help|"") sed -n '2,16p' "$0"; [ -n "${1:-}" ] ;;
  *) [ $# -eq 2 ] || { echo "usage: scripts/check-spec-trailer.sh BASE HEAD | --self-test" >&2; exit 2; }; check "$1" "$2" ;;
esac
