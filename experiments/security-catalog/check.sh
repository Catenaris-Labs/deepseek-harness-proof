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
node "$here/remote-compare.cjs" "$lsc" "$root/upstream" "$work"
node "$here/resource-compare.cjs" "$lsc" "$root/upstream" "$work"
cp "$here/Proofs.lean" "$here/Remote.lean" "$here/ResourceResolution.lean" "$work/"
cd "$work"
node "$lsc/tools/dist/lsc.js" gen --backend=lean SecurityProgram.ts
for mod in SecurityProgram.types SecurityProgram.def Proofs Remote ResourceResolution; do
  lean -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
for oracle in CatalogObservations RemoteObservations ResolutionObservations; do
  lean -j 1 -DwarningAsError=true "$oracle.lean"
  echo "$oracle: $(grep -c '^#guard' "$oracle.lean") matched the source"
done
{
  echo 'import ResourceResolution'
  awk '/^theorem / {print "#print axioms HarnessSecurity." $2}' Proofs.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Remote." $2}' Remote.lean
  awk '/^theorem / {print "#print axioms HarnessSecurity.Resolution." $2}' ResourceResolution.lean
} > Audit.lean
lean -j 1 Audit.lean > audit.log
cat audit.log
if grep -Eq 'sorryAx|^.*error:' audit.log; then exit 1; fi
