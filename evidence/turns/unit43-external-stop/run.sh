#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT43_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/turns/unit43-external-stop" && lake build)
stage=$(mktemp -d "$upstream/packages/core/agent-loop/tests/ext-stop-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/external-stop.spec.ts" "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_U43_DIR="$unit" ./node_modules/.bin/vitest run "${stage#"$upstream"/}/external-stop.spec.ts" "$@"
