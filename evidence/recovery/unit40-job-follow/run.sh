#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT40_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/recovery/unit40-job-follow" && lake build)
stage=$(mktemp -d "$upstream/apps/web/tests/job-follow-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/job-follow.e2e.ts" "$unit/../../shared/web-host.ts" "$unit/../../shared/compare-predictions.mjs" \
  "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_SNAPSHOT=replay DSH_UNIT40_DIR="$unit" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/job-follow.e2e.ts" "$@"
