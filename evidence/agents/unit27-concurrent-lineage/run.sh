#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/agents/unit27-concurrent-lineage" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage the suite and the shared smh helpers in a
# uniquely named directory beside the Web fixtures and clean it up.
shared="$unit_dir/../../shared"
stage=$(mktemp -d "$upstream_dir/apps/web/tests/concurrent-lineage-proof.XXXXXX")
test_file="$stage/concurrent-lineage.e2e.ts"
trap 'rm -f -- "$test_file" "$stage/compare-predictions.mjs" "$stage/probe-stream.mjs"; rmdir -- "$stage"' EXIT
cp -- "$unit_dir/concurrent-lineage.e2e.ts" "$test_file"
cp -- "$shared/compare-predictions.mjs" "$shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_CONCURRENT_LINEAGE_LEAN="$unit_dir/../../../lean/properties/agents/unit27-concurrent-lineage/.lake/build/bin/unit27-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "${test_file#"$upstream_dir"/}" "$@"
