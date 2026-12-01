#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit19-tool-job-results" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named directory and clean it up.
stage=$(mktemp -d "$upstream_dir/apps/web/tests/tool-job-results-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/tool-job-results.e2e.ts" "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_TOOL_JOB_RESULTS_LEAN="$unit_dir/../../../lean/properties/recovery/unit19-tool-job-results/.lake/build/bin/unit19-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/tool-job-results.e2e.ts" "$@"
