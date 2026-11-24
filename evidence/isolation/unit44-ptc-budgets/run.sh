#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "$unit/../../../upstream" && pwd)
(cd "$unit/../../../lean/properties/isolation/unit44-ptc-budgets" && lake build)
stage=$(mktemp -d "$upstream/packages/ptc-runtime/ptc-runtime-node/tests/ptc-budgets-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/ptc-budgets.spec.ts" "$stage/"
cd "$upstream"
DSH_U44_DIR="$unit" ./node_modules/.bin/vitest run "$stage/ptc-budgets.spec.ts" "$@"
