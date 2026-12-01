#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/agents/unit28-sibling-agents" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named directory and clean it up.
stage=$(mktemp -d "$upstream_dir/apps/web/tests/sibling-agents-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/sibling-agents.e2e.ts" "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_SIBLING_AGENTS_LEAN="$unit_dir/../../../lean/properties/agents/unit28-sibling-agents/.lake/build/bin/unit28-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/sibling-agents.e2e.ts" "$@"
