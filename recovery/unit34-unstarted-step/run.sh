#!/bin/sh
set -eu
unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "${DSH_UNIT34_UPSTREAM:-$unit_dir/../../upstream}" && pwd)
(cd "$unit_dir/lean" && lake build)
stage=$(mktemp -d "$upstream_dir/apps/web/tests/unstarted-step-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/unstarted-step.e2e.ts" "$unit_dir/../../test-support/web-host.ts" "$unit_dir/../../test-support/step-crash.ts" "$stage/"
cd -- "$upstream_dir"
DSH_NATIVE_EXECUTOR="$upstream_dir/packages/core/tool-executor-native/lib/index.js" DSH_SNAPSHOT=replay DSH_UNIT34_DIR="$unit_dir" ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/unstarted-step.e2e.ts" "$@"
