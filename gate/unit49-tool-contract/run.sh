#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
(cd "$unit/../unit1-gate/lean" && lake build)
(cd "$unit/../unit2-visibility/lean" && lake build)
(cd "$unit/lean" && lake build)
node "$unit/compare.mjs"
TSX_TSCONFIG_PATH="$unit/../../upstream/tsconfig.json" node --import "$unit/../../upstream/node_modules/tsx/dist/loader.mjs" "$unit/contract.ts"
(cd "$unit/../.." && TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs gate/unit49-tool-contract/compare-lineage.mjs)
(cd "$unit/../.." && TSX_TSCONFIG_PATH=upstream/tsconfig.json node --import ./upstream/node_modules/tsx/dist/loader.mjs gate/unit49-tool-contract/compare-fixed-view.mjs)
"$unit/../../upstream/node_modules/.bin/tsc" --noEmit --strict --skipLibCheck --module nodenext "$unit/lineage-types.mts"
