#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit20-result-stream-recovery" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named copy and clean it up.
reserve=$(mktemp "$upstream_dir/apps/web/tests/result-stream-recovery-proof.XXXXXX")
test_file="$reserve.e2e.ts"
trap 'rm -f -- "$reserve" "$test_file"' EXIT
mv -- "$reserve" "$test_file"
cp -- "$unit_dir/result-stream-recovery.e2e.ts" "$test_file"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_RESULT_STREAM_RECOVERY_LEAN="$unit_dir/../../../lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$test_file")" "$@"
