#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT37_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/gate/unit37-hook-identity" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/hook-identity-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/hook-identity.e2e.ts" "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
# The original checkout retains its historical descriptor and test-lock controls.
if [ "$(git rev-parse HEAD)" = "$(cat "$unit/../../baseline/original.rev")" ]; then
  DSH_UNIT37_ORIGINAL=1
else
  DSH_UNIT37_ORIGINAL=0
fi
export DSH_UNIT37_ORIGINAL
DSH_SNAPSHOT=replay DSH_UNIT37_JUDGE="$unit/../../../lean/properties/gate/unit37-hook-identity/.lake/build/bin/unit37-judge" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/hook-identity.e2e.ts" "$@"
