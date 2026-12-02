#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/agents/unit30-child-rewake" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage the suite and the shared smh helpers in a
# uniquely named directory beside the Web fixtures and clean it up.
shared="$unit_dir/../../shared"
stage=$(mktemp -d "$upstream_dir/apps/web/tests/child-rewake-proof.XXXXXX")
test_file="$stage/child-rewake.e2e.ts"
trap 'rm -f -- "$test_file" "$stage/compare-predictions.mjs" "$stage/probe-stream.mjs"; rmdir -- "$stage"' EXIT
cp -- "$unit_dir/child-rewake.e2e.ts" "$test_file"
cp -- "$shared/compare-predictions.mjs" "$shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
# The model follows the original; on the fork's checkout the suite compares with its `fixed`
# variant. A staged copy without git is the original (mutation runs there).
rev=$(git rev-parse HEAD 2>/dev/null || true)
original=$(cat "$unit_dir/../../baseline/original.rev" 2>/dev/null || true)
if [ -n "$rev" ] && [ -n "$original" ] && [ "$rev" != "$original" ]; then
  export SMH_MODEL_VARIANT=fixed
fi
DSH_SNAPSHOT=replay DSH_CHILD_REWAKE_LEAN="$unit_dir/../../../lean/properties/agents/unit30-child-rewake/.lake/build/bin/unit30-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "${test_file#"$upstream_dir"/}" "$@"
