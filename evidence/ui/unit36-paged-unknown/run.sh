#!/bin/sh
set -eu
unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "${DSH_UNIT36_UPSTREAM:-$unit_dir/../../../upstream}" && pwd)
(cd "$unit_dir/../../../lean/properties/ui/unit36-paged-unknown" && lake build)
stage=$(mktemp -d "$upstream_dir/apps/web/tests/paged-card-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/paged-unknown.e2e.ts" "$unit_dir/../../shared/paged-cards.ts" "$unit_dir/../../shared/web-host.ts" "$unit_dir/../../shared/step-crash.ts" \
  "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"
cd -- "$upstream_dir"
DSH_NATIVE_EXECUTOR="$upstream_dir/packages/core/tool-executor-native/lib/index.js" DSH_SNAPSHOT=replay DSH_UNIT36_DIR="$unit_dir" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/paged-unknown.e2e.ts" "$@"
