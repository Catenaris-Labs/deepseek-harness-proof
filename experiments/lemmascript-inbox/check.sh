#!/bin/sh
set -eu
: "${LSC_ROOT:?set LSC_ROOT to the built LemmaScript source checkout}"
lsc_root=$(cd "$LSC_ROOT" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
upstream="$here/../../upstream"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

node "$here/extract.cjs" "$lsc_root" "$upstream" "$work"
cd "$work"
node "$lsc_root/tools/dist/lsc.js" extract inbox.ts > raw.json
# lsc includes an absolute input path in the IR. Normalize only that field.
node -e 'const fs = require("node:fs"); const ir = JSON.parse(fs.readFileSync("raw.json")); ir.file = "inbox.ts"; fs.writeFileSync("inbox.ir.json", JSON.stringify(ir, null, 2) + "\n")'
node "$lsc_root/tools/dist/lsc.js" gen --backend=lean inbox.ts
for file in inbox.ts inbox.ir.json inbox.types.lean inbox.def.lean; do
  diff -u "$here/$file" "$work/$file"
done
cp "$here/inbox.proof.lean" "$work/"
node "$here/full/lower.cjs" "$lsc_root" "$upstream" "$work"
node "$lsc_root/tools/dist/lsc.js" gen --backend=lean RecoveryProgram.ts
for file in RecoveryProgram.ts RecoveryProgram.types.lean RecoveryProgram.def.lean; do
  diff -u "$here/full/$file" "$work/$file"
done
cp "$here/full/Recovery.lean" "$here/full/RecoveryProofs.lean" "$here/full/Compare.lean" "$work/"
node "$here/full/fixtures.cjs" "$lsc_root" "$upstream" > "$work/fixtures.jsonl"
cd "$lsc_root"
lake build LemmaScript
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  for module in inbox.types inbox.def inbox.proof RecoveryProgram.types RecoveryProgram.def Recovery RecoveryProofs; do
    lean -DwarningAsError=true --root="$1" -o "$1/$module.olean" "$1/$module.lean"
  done
  lean -DwarningAsError=true --root="$1" --run "$1/Compare.lean" < "$1/fixtures.jsonl"
' sh "$work"
