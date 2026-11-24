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

skip_report=$(mktemp)
summarize() {
  status=$?
  echo "== skipped certificates"
  if [ -s "$skip_report" ]; then cat "$skip_report"; else echo "none recorded"; fi
  rm -f "$skip_report"
  exit "$status"
}
trap summarize EXIT

echo "== baseline"
sh test-support/apply-fixes.sh --check

echo "== Lean build and theorem audit"
(cd model && lake build Model model-replay)
python3 test-support/check-lean-models.py

echo "== shared model refinements"
"$SMH" model status . --check
SMH_ROOT="$smh_root" python3 test-support/check-session-coverage.py

echo "== original and patched Host, approval, inbox, recovery and card recordings"
python3 test-support/check-recorded-cases.py

echo "== finite deployment domains checked by the Lean kernel"
python3 test-support/check-kernel-recordings.py --skip-report "$skip_report"

echo "== component diffs"
sh test-support/check-component-diffs.sh
