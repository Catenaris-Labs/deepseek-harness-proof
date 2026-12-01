#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/agents/unit31-same-turn-calls" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named directory and clean it up.
stage=$(mktemp -d "$upstream_dir/apps/web/tests/same-turn-calls-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/same-turn-calls.e2e.ts" "$unit_dir/../../shared/compare-predictions.mjs" "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
# The original checkout lacks the duplicate-ID admission check, so the fixture's extra
# prefix calls and the rejection checks apply to other checkouts only.
if [ "$(git rev-parse HEAD 2>/dev/null || true)" = "$(cat "$unit_dir/../../baseline/original.rev")" ]; then
  DSH_UNIT31_BASELINE=${DSH_UNIT31_BASELINE:-1}
else
  DSH_UNIT31_BASELINE=${DSH_UNIT31_BASELINE:-0}
fi
export DSH_UNIT31_BASELINE
DSH_SNAPSHOT=replay DSH_SAME_TURN_LEAN="$unit_dir/../../../lean/properties/agents/unit31-same-turn-calls/.lake/build/bin/unit31-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/same-turn-calls.e2e.ts" "$@"
