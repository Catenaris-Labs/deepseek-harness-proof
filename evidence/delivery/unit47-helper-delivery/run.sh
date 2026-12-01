#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "$unit/../../../upstream" && pwd)
(cd "$unit/../../../lean/properties/delivery/unit47-helper-delivery" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/helper-delivery-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/helper-delivery.e2e.ts" "$unit/../../shared/seeded-delivery.ts" "$unit/../../shared/compare-predictions.mjs" \
  "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_U47_DIR="$unit" DSH_U47_LEAN="$unit/../../../lean/properties/delivery/unit47-helper-delivery/.lake/build/bin/unit47-judge" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/helper-delivery.e2e.ts" "$@"
