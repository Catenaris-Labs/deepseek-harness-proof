#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit21-host-crash-recovery" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named copy and clean it up.
stage=$(mktemp -d "$upstream_dir/apps/web/tests/host-crash-recovery-proof.XXXXXX")
test_file="$stage/host-crash-recovery.e2e.ts"
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/host-crash-recovery.e2e.ts" "$test_file"
cp -- "$unit_dir/../../shared/web-host.ts" "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
# The model follows the original; on the fork's checkout the suite compares with its `fixed`
# variant. A staged copy without git is the original (mutation runs there).
rev=$(git rev-parse HEAD 2>/dev/null || true)
original=$(cat "$unit_dir/../../baseline/original.rev" 2>/dev/null || true)
if [ -n "$rev" ] && [ -n "$original" ] && [ "$rev" != "$original" ]; then
  export SMH_MODEL_VARIANT=fixed
fi
DSH_SNAPSHOT=replay DSH_HOST_CRASH_RECOVERY_LEAN="$unit_dir/../../../lean/properties/recovery/unit21-host-crash-recovery/.lake/build/bin/unit21-judge" \
  DSH_UNIT21_FIXTURE="$unit_dir/crash-barrier.mjs" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/host-crash-recovery.e2e.ts" "$@"
