#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "${DSH_UNIT23_UPSTREAM:-$unit_dir/../../../upstream}" && pwd)
(cd "$unit_dir/../../../lean/properties/approval/unit23-approval-host-crash" && lake build)

stage=$(mktemp -d "$upstream_dir/apps/web/tests/approval-host-crash-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/approval-host-crash.e2e.ts" "$unit_dir/../../shared/web-host.ts" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_UNIT23_JUDGE="$unit_dir/../../../lean/properties/approval/unit23-approval-host-crash/.lake/build/bin/unit23-judge" \
  DSH_UNIT23_FIXTURE="$unit_dir/../../recovery/unit21-host-crash-recovery/crash-barrier.mjs" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/approval-host-crash.e2e.ts" "$@"
