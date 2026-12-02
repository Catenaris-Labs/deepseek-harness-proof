#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT38_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/recovery/unit38-job-host-crash" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/job-crash-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/job-crash.e2e.ts" "$unit/../../shared/web-host.ts" "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
# The model follows the original; on the fork's checkout the suite compares with its `fixed`
# variant. A staged copy without git is the original (mutation runs there).
rev=$(git rev-parse HEAD 2>/dev/null || true)
original=$(cat "$unit/../../baseline/original.rev" 2>/dev/null || true)
if [ -n "$rev" ] && [ -n "$original" ] && [ "$rev" != "$original" ]; then
  export SMH_MODEL_VARIANT=fixed
fi
DSH_SNAPSHOT=replay DSH_UNIT38_DIR="$unit" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/job-crash.e2e.ts" "$@"
