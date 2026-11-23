#!/bin/sh
# See README for the separate per-unit system and mutation suites.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"

smh_root=${SMH_ROOT:-../semantic-modeling-harness}
smh_root=$(cd "$smh_root" && pwd)
SMH="$smh_root/bin/smh"
export SMH
if [ "$(git -C "$smh_root" rev-parse HEAD)" != "$(cat smh.rev)" ]; then
  echo "Expected smh at the revision in smh.rev ($smh_root)" >&2
  exit 1
fi
for source in Smh.lean Smh/Protocol.lean Smh/Machine.lean Smh/Refinement.lean; do
  cmp "smh-lean/$source" "$smh_root/lean/$source"
done

echo "== baseline"
sh test-support/apply-fixes.sh --check

echo "== Lean build and theorem audit"
(cd model && lake build Model model-replay)
python3 test-support/check-lean-models.py

echo "== shared model refinements"
"$SMH" model status . --check

echo "== recorded Host stops, SDK approvals, inbox claims, cold repair and chat cards"
python3 test-support/check-recorded-cases.py

echo "== component diffs"
sh test-support/check-component-diffs.sh
