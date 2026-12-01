#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/turns/unit17-stop-boundary" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named directory and clean it up.
stage=$(mktemp -d "$upstream_dir/apps/web/tests/stop-boundary-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/stop-boundary.e2e.ts" "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_STOP_BOUNDARY_LEAN="$unit_dir/../../../lean/properties/turns/unit17-stop-boundary/.lake/build/bin/unit17-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/stop-boundary.e2e.ts" "$@"
