#!/bin/sh
# Apply evidence/baseline/fixes.series to upstream/, or check that it is applied.
#   apply-fixes.sh          apply the series to a clean 2e39e70 checkout
#   apply-fixes.sh --append-last  apply the last patch to an exact copy of the prior baseline
#   apply-fixes.sh --check  exit 1 unless upstream/ equals 2e39e70 + series
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
base=2e39e70496aa02986ca6a820c5d497e816b69d7e
up="$root/upstream"
series=$(grep -v '^#' "$root/evidence/baseline/fixes.series")

[ "$(git -C "$up" rev-parse HEAD)" = "$base" ] || { echo "upstream/ is not at $base" >&2; exit 1; }

if [ "${1:-}" = "--check" ] || [ "${1:-}" = "--append-last" ]; then
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  git clone -q --local --no-checkout "$up" "$tmp/wt"
  git -C "$tmp/wt" checkout -q --detach "$base"
  last=$(printf '%s\n' "$series" | tail -n 1)
  for p in $series; do
    if [ "${1:-}" = "--append-last" ] && [ "$p" = "$last" ]; then break; fi
    git -C "$tmp/wt" apply "$root/$p"
  done
  if [ "$(git -C "$tmp/wt" diff HEAD --)" = "$(git -C "$up" diff HEAD --)" ]; then
    if [ "${1:-}" = "--append-last" ]; then
      git -C "$up" apply "$root/$last"
      echo "applied $last"
    else
      echo "upstream/ matches 2e39e70 + fixes.series"
    fi
  else
    echo "upstream/ differs from 2e39e70 + fixes.series" >&2; exit 1
  fi
  exit 0
fi

[ -z "$(git -C "$up" status --porcelain --untracked-files=no)" ] || {
  echo "upstream/ has local changes; run with --check, or reset it first" >&2; exit 1; }
for p in $series; do
  git -C "$up" apply "$root/$p"
  echo "applied $p"
done
