#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT51_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/isolation/unit51-ptc-admission" && lake build)
stage=$(mktemp -d "$upstream/packages/ptc-runtime/ptc-runtime-node/tests/ptc-admission-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/ptc-admission.spec.ts" "$unit/../../shared/compare-predictions.mjs" "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_U51_DIR="$unit" ./node_modules/.bin/vitest run "${stage#"$upstream"/}/ptc-admission.spec.ts" "$@"
