#!/bin/sh
# Apply test-support/fixes.series to upstream/, or check that it is applied.
#   apply-fixes.sh          apply the series to a clean 2e39e70 checkout
#   apply-fixes.sh --check  exit 1 unless upstream/ equals 2e39e70 + series
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
base=2e39e70496aa02986ca6a820c5d497e816b69d7e
up="$root/upstream"
series=$(grep -v '^#' "$root/test-support/fixes.series")

[ "$(git -C "$up" rev-parse HEAD)" = "$base" ] || { echo "upstream/ is not at $base" >&2; exit 1; }

if [ "${1:-}" = "--check" ]; then
  tmp=$(mktemp -d)
  trap 'git -C "$up" worktree remove --force "$tmp/wt" >/dev/null 2>&1 || true; rm -rf "$tmp"' EXIT
  git -C "$up" worktree add -q --detach "$tmp/wt" "$base"
  for p in $series; do git -C "$tmp/wt" apply "$root/$p"; done
  if [ "$(git -C "$tmp/wt" diff)" = "$(git -C "$up" diff)" ]; then
    echo "upstream/ matches 2e39e70 + fixes.series"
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
