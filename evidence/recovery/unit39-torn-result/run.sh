#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT39_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/recovery/unit39-torn-result" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/torn-result-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/torn-result.e2e.ts" "$unit/../../shared/web-host.ts" "$unit/../../shared/unknown-result-provider.ts" \
  "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_UNIT39_DIR="$unit" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/torn-result.e2e.ts" "$@"
