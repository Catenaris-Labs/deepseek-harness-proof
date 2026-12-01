#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit20-result-stream-recovery" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named directory and clean it up.
stage=$(mktemp -d "$upstream_dir/apps/web/tests/result-stream-recovery-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/result-stream-recovery.e2e.ts" "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_RESULT_STREAM_RECOVERY_LEAN="$unit_dir/../../../lean/properties/recovery/unit20-result-stream-recovery/.lake/build/bin/unit20-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/result-stream-recovery.e2e.ts" "$@"
