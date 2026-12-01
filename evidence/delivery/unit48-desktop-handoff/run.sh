#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "$unit/../../../upstream" && pwd)
(cd "$unit/../../../lean/properties/delivery/unit48-desktop-handoff" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/desktop-handoff-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/desktop-handoff.e2e.ts" "$unit/../../shared/seeded-delivery.ts" "$unit/../../shared/compare-predictions.mjs" \
  "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_U48_DIR="$unit" DSH_U48_LEAN="$unit/../../../lean/properties/delivery/unit48-desktop-handoff/.lake/build/bin/unit48-judge" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/desktop-handoff.e2e.ts" "$@"
