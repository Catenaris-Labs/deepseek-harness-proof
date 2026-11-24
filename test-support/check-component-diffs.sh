#!/bin/sh
# Build units 9–52 with check-lean-models.py first. Run from any directory.
set -eu
cd "$(dirname "$0")/.."
export TSX_TSCONFIG_PATH=upstream/tsconfig.json
for check in \
  */unit9-*/compare-gateway.mjs */unit13-*/compare-admission.mjs */unit14-*/compare-claims.mjs \
  */unit15-*/compare-replies.mjs */unit17-*/compare-pipeline.mjs */unit18-*/compare-retry.mjs \
  */unit19-*/compare-jobs.mjs */unit20-*/compare-frames.mjs */unit20-*/compare-journal.mjs test-support/compare-cold-repair.mjs \
  test-support/compare-delivery.mjs test-support/compare-session-files.mjs test-support/compare-descriptors.mjs test-support/compare-viewer-policy.mjs */unit23-*/compare-windows.mjs */unit24-*/compare-approval.mjs test-support/compare-call-visits.mjs \
  */unit28-*/compare-notices.mjs */unit29-*/compare-siblings.mjs */unit31-*/compare-readback.mjs */unit34-*/compare-fork.mjs */unit35-*/compare-windows.mjs \
  */unit39-*/compare-framing.mjs */unit40-*/compare-ring.mjs */unit41-*/compare-windows.mjs \
  */unit42-*/compare-journal.mjs */unit44-*/compare-ledger.mjs */unit45-*/compare-file.mjs \
  */unit47-*/compare-helper.mjs */unit52-*/compare-receipts.mjs; do
  node --import ./upstream/node_modules/tsx/dist/loader.mjs "$check"
done
python3 test-support/compare-process-io.py
sh gate/unit49-tool-contract/run.sh
