#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT42_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/turns/unit42-manual-retry" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/manual-retry-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/manual-retry.e2e.ts" "$unit/../../shared/web-host.ts" "$unit/../../shared/compare-predictions.mjs" \
  "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_UNIT42_DIR="$unit" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/manual-retry.e2e.ts" "$@"
