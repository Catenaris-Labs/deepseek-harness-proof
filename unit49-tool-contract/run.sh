#!/bin/sh
set -eu
unit=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
(cd "$unit/../unit1-gate/lean" && lake build)
(cd "$unit/../unit2-visibility/lean" && lake build)
(cd "$unit/lean" && lake build)
node "$unit/compare.mjs"
