#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "$unit/../../../upstream" && pwd)
(cd "$unit/../../../lean/properties/delivery/unit45-large-delivery" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/large-delivery-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/large-delivery.e2e.ts" "$unit/../../shared/seeded-delivery.ts" "$unit/../../shared/compare-predictions.mjs" \
  "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_U45_DIR="$unit" DSH_U45_LEAN="$unit/../../../lean/properties/delivery/unit45-large-delivery/.lake/build/bin/unit45-judge" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/large-delivery.e2e.ts" "$@"
