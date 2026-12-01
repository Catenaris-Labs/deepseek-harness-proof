#!/bin/sh
set -eu
unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "${DSH_UNIT33_UPSTREAM:-$unit_dir/../../../upstream}" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit33-interrupted-step" && lake build)
stage=$(mktemp -d "$upstream_dir/apps/web/tests/interrupted-step-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/interrupted-step.e2e.ts" "$unit_dir/../../shared/web-host.ts" "$unit_dir/../../shared/step-crash.ts" \
  "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"
cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_UNIT33_DIR="$unit_dir" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/interrupted-step.e2e.ts" "$@"
