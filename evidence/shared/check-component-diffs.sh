#!/bin/sh
# Build units 9–52 with check-lean-models.py first. Run from any directory.
set -eu
cd "$(dirname "$0")/../.."
export TSX_TSCONFIG_PATH=upstream/tsconfig.json
# The models follow the original; on the fork's checkout compare with their `fixed` variants.
rev=$(git -C upstream rev-parse HEAD 2>/dev/null || true)
if [ -n "$rev" ] && [ "$rev" != "$(cat evidence/baseline/original.rev)" ]; then
  export SMH_MODEL_VARIANT=fixed
fi
for check in \
  evidence/*/unit9-*/compare-gateway.mjs evidence/*/unit13-*/compare-admission.mjs evidence/*/unit14-*/compare-claims.mjs \
  evidence/*/unit15-*/compare-replies.mjs evidence/*/unit17-*/compare-pipeline.mjs evidence/*/unit18-*/compare-retry.mjs \
  evidence/*/unit19-*/compare-jobs.mjs evidence/*/unit20-*/compare-frames.mjs evidence/*/unit20-*/compare-journal.mjs evidence/shared/compare-cold-repair.mjs \
  evidence/shared/compare-delivery.mjs evidence/shared/compare-session-files.mjs evidence/shared/compare-descriptors.mjs evidence/shared/compare-viewer-policy.mjs evidence/*/unit23-*/compare-windows.mjs evidence/*/unit24-*/compare-approval.mjs evidence/shared/compare-call-visits.mjs \
  evidence/*/unit28-*/compare-notices.mjs evidence/*/unit29-*/compare-siblings.mjs evidence/*/unit31-*/compare-readback.mjs evidence/*/unit34-*/compare-fork.mjs evidence/*/unit35-*/compare-windows.mjs \
  evidence/*/unit39-*/compare-framing.mjs evidence/*/unit40-*/compare-ring.mjs evidence/*/unit41-*/compare-windows.mjs \
  evidence/*/unit42-*/compare-journal.mjs evidence/*/unit44-*/compare-ledger.mjs evidence/*/unit45-*/compare-file.mjs \
  evidence/*/unit47-*/compare-helper.mjs evidence/*/unit52-*/compare-receipts.mjs; do
  node --import ./upstream/node_modules/tsx/dist/loader.mjs "$check"
done
python3 evidence/shared/compare-process-io.py
sh evidence/gate/unit49-tool-contract/run.sh
