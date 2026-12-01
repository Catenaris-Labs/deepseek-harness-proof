#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "$unit_dir/../../../upstream" && pwd)
(cd "$unit_dir/../../../lean/properties/delivery/unit22-file-delivery" && lake build)

stage=$(mktemp -d "$upstream_dir/apps/web/tests/file-delivery-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/file-delivery.e2e.ts" "$unit_dir/../../shared/web-host.ts" "$unit_dir/../../shared/compare-predictions.mjs" \
  "$unit_dir/../../shared/probe-stream.mjs" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_UNIT22_JUDGE="$unit_dir/../../../lean/properties/delivery/unit22-file-delivery/.lake/build/bin/unit22-judge" \
  DSH_UNIT22_FIXTURE="$unit_dir/../../recovery/unit21-host-crash-recovery/crash-barrier.mjs" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/file-delivery.e2e.ts" "$@"
