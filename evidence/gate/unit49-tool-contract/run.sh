#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
(cd "$unit/../../../lean/properties/gate/unit1-gate" && lake build)
(cd "$unit/../../../lean/properties/gate/unit2-visibility" && lake build)
(cd "$unit/../../../lean/properties/gate/unit49-tool-contract" && lake build)
node "$unit/compare.mjs"
TSX_TSCONFIG_PATH="$unit/../../../upstream/tsconfig.json" node --import "$unit/../../../upstream/node_modules/tsx/dist/loader.mjs" "$unit/contract.ts"
(cd "$unit/../../.." && TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs evidence/gate/unit49-tool-contract/compare-lineage.mjs)
(cd "$unit/../../.." && TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs evidence/gate/unit49-tool-contract/compare-fixed-view.mjs)
"$unit/../../../upstream/node_modules/.bin/tsc" --noEmit --strict --skipLibCheck --module nodenext "$unit/lineage-types.mts"
