#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/recovery/unit40-job-follow" && lake build)

# The upstream Web test harness expects files inside its Vitest include and
# resolves Playwright from apps/web. Stage a uniquely named copy and clean it up.
reserve=$(mktemp "$upstream_dir/apps/web/tests/job-gap-screen-proof.XXXXXX")
test_file="$reserve.e2e.ts"
trap 'rm -f -- "$reserve" "$test_file"' EXIT
mv -- "$reserve" "$test_file"
cp -- "$unit_dir/job-gap-screen.e2e.ts" "$test_file"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_U40_LEAN="$unit_dir/../../../lean/properties/recovery/unit40-job-follow/.lake/build/bin/unit40-screen" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$test_file")" "$@"
