#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/approval/unit16-auto-review-failure" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named copy and clean it up.
reserve=$(mktemp "$upstream_dir/apps/web/tests/auto-review-failure-proof.XXXXXX")
test_file="$reserve.e2e.ts"
trap 'rm -f -- "$reserve" "$test_file"' EXIT
mv -- "$reserve" "$test_file"
cp -- "$unit_dir/auto-review-failure.e2e.ts" "$test_file"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_AUTO_REVIEW_FAILURE_LEAN="$unit_dir/../../../lean/properties/approval/unit16-auto-review-failure/.lake/build/bin/unit16-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$test_file")" "$@"
