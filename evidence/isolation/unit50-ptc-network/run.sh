#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream=$(CDPATH='' cd -- "${DSH_UNIT50_UPSTREAM:-$unit/../../../upstream}" && pwd)
(cd "$unit/../../../lean/properties/isolation/unit50-ptc-network" && lake build)
stage=$(mktemp -d "$upstream/packages/ptc-runtime/ptc-runtime-node/tests/ptc-network-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp "$unit/ptc-network.spec.ts" "$unit/../unit8-network-isolation/network-seatbelt.ts" "$unit/../../shared/compare-predictions.mjs" \
  "$unit/../../shared/probe-stream.mjs" "$stage/"
cd "$upstream"
DSH_U50_DIR="$unit" ./node_modules/.bin/vitest run "${stage#"$upstream"/}/ptc-network.spec.ts" "$@"
