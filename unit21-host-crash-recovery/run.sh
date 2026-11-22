#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../upstream" && pwd)
(cd "$unit_dir/lean" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named copy and clean it up.
reserve=$(mktemp "$upstream_dir/apps/web/tests/host-crash-recovery-proof.XXXXXX")
test_file="$reserve.e2e.ts"
trap 'rm -f -- "$reserve" "$test_file"' EXIT
mv -- "$reserve" "$test_file"
cp -- "$unit_dir/host-crash-recovery.e2e.ts" "$test_file"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_HOST_CRASH_RECOVERY_LEAN="$unit_dir/lean/.lake/build/bin/unit21-judge" \
  DSH_UNIT21_FIXTURE="$unit_dir/crash-barrier.mjs" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$test_file")" "$@"
