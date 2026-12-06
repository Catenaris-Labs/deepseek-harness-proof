#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
: "${LSC_ROOT:?set LSC_ROOT to the built LemmaScript checkout}"
lsc=$(CDPATH='' cd -- "$LSC_ROOT" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pi_commit=cf9b1ba2afff889d676cfe76a87357bf5478f171
if [ -n "${PI_AGENT_LOOP:-}" ]; then
  cp "$PI_AGENT_LOOP" "$work/agent-loop.ts"
else
  curl -fsSL "https://raw.githubusercontent.com/earendil-works/pi/$pi_commit/packages/agent/src/agent-loop.ts" -o "$work/agent-loop.ts"
fi
node "$here/extract.cjs" "$lsc" "$work/agent-loop.ts" "$root/upstream" "$work"
cp "$here/PermissionProof.lean" "$here/MethodPermissions.lean" "$here/PermissionIR.lean" "$here/SourcePermissions.lean" "$work/"
(cd "$work" && node "$lsc/tools/dist/lsc.js" gen --backend=lean PermissionProgram.ts)
node "$here/compare.cjs" "$lsc" "$work/agent-loop.ts" "$root/upstream" "$work"
export ELAN_TOOLCHAIN=$(cat "$lsc/lean-toolchain")
libs=$(cd "$lsc" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$libs"
cd "$work"
node "$here/../lemmascript-catalog/method-refinements.cjs" "$lsc" "$work" PermissionProgram.ts
node "$here/permission-ir.cjs" "$lsc" "$work"
for mod in PermissionProgram.types PermissionProgram.def MethodRefinements PermissionProof MethodPermissions PermissionIR PermissionIRProofs SourcePermissions; do
  lean -j 1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -j 1 -DwarningAsError=true BodyObservations.lean
echo "BodyObservations: $(grep -c '^#guard' BodyObservations.lean) Lean assertions matched observed slots"
