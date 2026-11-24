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
  cmp "lean/smh/$source" "$smh_root/lean/$source"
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
sh evidence/baseline/apply-fixes.sh --check

echo "== Lean build and theorem audit"
(cd lean/model && lake build Model model-replay)
python3 evidence/shared/check-lean-models.py

echo "== shared model refinements"
"$SMH" model status . --model lean/model --check
SMH_ROOT="$smh_root" python3 evidence/shared/check-session-coverage.py
python3 evidence/shared/check-properties.py

echo "== original and patched Host, approval, inbox, recovery and card recordings"
python3 evidence/shared/check-recorded-cases.py

echo "== finite deployment domains checked by the Lean kernel"
python3 evidence/shared/check-kernel-recordings.py --skip-report "$skip_report"

echo "== component diffs"
sh evidence/shared/check-component-diffs.sh
