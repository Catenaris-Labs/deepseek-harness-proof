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
side_log=$(mktemp)
summarize() {
  status=$?
  # An interrupted run must not leave the parallel checks running.
  [ -z "${side:-}" ] || kill "$side" 2>/dev/null || true
  echo "== skipped certificates"
  if [ -s "$skip_report" ]; then cat "$skip_report"; else echo "none recorded"; fi
  rm -f "$skip_report" "$side_log"
  echo "== total $(( $(date +%s) - check_start ))s"
  exit "$status"
}
check_start=$(date +%s)
trap summarize EXIT
took() { echo "   ($(( $(date +%s) - $1 ))s)"; }

echo "== baseline"
t=$(date +%s)
python3 evidence/shared/host_baseline.py
took "$t"

echo "== A-tier rule and source traces (original and patched)"
t=$(date +%s)
python3 evidence/shared/check-a-traces.py
python3 evidence/shared/check-probe-stream.py
took "$t"

echo "== Lean build and theorem audit"
t=$(date +%s)
(cd lean/model && lake build Model model-replay)
python3 evidence/shared/check-lean-models.py
took "$t"

echo "== Independent rule judges and documented alternatives on both checkouts"
t=$(date +%s)
python3 evidence/shared/check-a-judges.py
python3 evidence/shared/check-visibility-judges.py
python3 evidence/shared/check-ptc-judges.py
python3 evidence/shared/check-argument-judges.py
python3 evidence/shared/check-domain-judges.py
python3 evidence/shared/check-component-judges.py
took "$t"

# The Host recordings dominate the run. The remaining checks read the built Lean
# packages and the upstream/ checkout only, so they run alongside and report afterwards.
(
  set -e
  echo "== shared model refinements"
  t=$(date +%s)
  "$SMH" model status . --model lean/model --check
  SMH_ROOT="$smh_root" python3 evidence/shared/check-session-coverage.py
  python3 evidence/shared/check-properties.py
  took "$t"

  echo "== finite deployment domains checked by the Lean kernel"
  t=$(date +%s)
  python3 evidence/shared/check-kernel-recordings.py --skip-report "$skip_report"
  took "$t"

  echo "== component diffs"
  t=$(date +%s)
  sh evidence/shared/check-component-diffs.sh
  took "$t"
) > "$side_log" 2>&1 &
side=$!

echo "== original and patched Host, approval, inbox, recovery and card recordings"
t=$(date +%s)
recorded=0
python3 evidence/shared/check-recorded-cases.py || recorded=$?
took "$t"

side_status=0
wait "$side" || side_status=$?
cat "$side_log"
[ "$recorded" -eq 0 ] && [ "$side_status" -eq 0 ]
