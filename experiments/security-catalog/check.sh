#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
: "${LSC_ROOT:?set LSC_ROOT to the built LemmaScript checkout}"
: "${PI_ROOT:?set PI_ROOT to the pinned Pi source tree}"
lsc=$(CDPATH='' cd -- "$LSC_ROOT" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export ELAN_TOOLCHAIN=$(cat "$lsc/lean-toolchain")
libs=$(cd "$lsc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$libs"
node "$here/extract.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
node "$here/compare.cjs" "$lsc" "$PI_ROOT" "$root/upstream" "$work"
cp "$here/Proofs.lean" "$work/"
cd "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean SecurityProgram.ts
for mod in SecurityProgram.types SecurityProgram.def Proofs; do
  lean -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
awk '/^theorem / {print "#print axioms HarnessSecurity." $2}' Proofs.lean > Axioms.body
(cat <<'EOF'
import Proofs
EOF
cat Axioms.body) > Audit.lean
lean -j 1 Audit.lean > audit.log
cat audit.log
if grep -Eq 'sorryAx|^.*error:' audit.log; then exit 1; fi
