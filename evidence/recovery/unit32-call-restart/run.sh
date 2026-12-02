#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "${DSH_UNIT32_UPSTREAM:-$unit_dir/../../../upstream}" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit32-call-restart" && lake build)

stage=$(mktemp -d "$upstream_dir/apps/web/tests/call-restart-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/call-restart.e2e.ts" "$unit_dir/../../shared/web-host.ts" "$unit_dir/../../shared/compare-predictions.mjs" \
  "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
# The model follows the original; on the fork's checkout the suite compares with its `fixed`
# variant. A staged copy without git is the original (mutation runs there).
rev=$(git rev-parse HEAD 2>/dev/null || true)
original=$(cat "$unit_dir/../../baseline/original.rev" 2>/dev/null || true)
if [ -n "$rev" ] && [ -n "$original" ] && [ "$rev" != "$original" ]; then
  export SMH_MODEL_VARIANT=fixed
fi
DSH_SNAPSHOT=replay DSH_UNIT32_PROBE="$unit_dir/probe.mjs" DSH_UNIT32_JUDGE="$unit_dir/../../../lean/properties/recovery/unit32-call-restart/.lake/build/bin/unit32-judge" \
  DSH_FLUSH_FIXTURE="$unit_dir/../unit21-host-crash-recovery/crash-barrier.mjs" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/call-restart.e2e.ts" "$@"
