#!/bin/sh
# Rerun the repository's checks in one go:
#   1. upstream/ is 2e39e70 plus test-support/fixes.series
#   2. every Lean unit builds (units 1–52 and gate/side-lookup)
#   3. no theorem in units 9–52 depends on an axiom beyond the standard three
#   4. the Lean-vs-TypeScript component diffs for units 9–52 agree
# The smh checks for units 1–8 and the browser regressions are separate; see
# each unit's REPORT.md.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"

echo "== baseline"
sh test-support/apply-fixes.sh --check

echo "== lean build"
for d in */unit*/lean gate/side-lookup/lean; do
  (cd "$d" && lake build >/dev/null) || { echo "build failed: $d" >&2; exit 1; }
done
echo "all Lean units build"

echo "== axiom audit"
python3 test-support/check-lean-models.py | grep 'checked'

echo "== component diffs"
sh test-support/check-component-diffs.sh
