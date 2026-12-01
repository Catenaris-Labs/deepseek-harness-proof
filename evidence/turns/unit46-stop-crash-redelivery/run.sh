#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT46_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/turns/unit46-stop-crash-redelivery" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/stop-crash-redelivery-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/stop-crash-redelivery.e2e.ts" "$unit/../../shared/web-host.ts" "$unit/../../shared/unknown-result-provider.ts" \
  "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_UNIT46_DIR="$unit" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/stop-crash-redelivery.e2e.ts" "$@"
