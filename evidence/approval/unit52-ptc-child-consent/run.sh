#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "$unit/../../../upstream" && pwd)
(cd "$unit/../../../lean/properties/approval/unit52-ptc-child-consent" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/child-consent-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/child-consent.e2e.ts" "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_U52_DIR="$unit" DSH_U52_LEAN="$unit/../../../lean/properties/approval/unit52-ptc-child-consent/.lake/build/bin/unit52-judge" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/child-consent.e2e.ts" "$@"
