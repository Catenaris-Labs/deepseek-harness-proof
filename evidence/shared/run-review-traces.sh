#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
for n in 10 11 12 16; do (cd "$root"/lean/properties/*/unit"$n"-* && lake build); done
cd "$root/upstream"
stage=$(mktemp -d apps/web/tests/review-traces.XXXXXX)
trap 'rm -f -- "$stage/review.e2e.ts" "$stage/compare-predictions.mjs" "$stage/probe-stream.mjs"; rmdir -- "$stage"' EXIT
cp "$root/evidence/shared/review-traces.e2e.ts" "$stage/review.e2e.ts"
cp "$root/evidence/shared/compare-predictions.mjs" "$root/evidence/shared/probe-stream.mjs" "$stage/"
DSH_PROOF_ROOT="$root" DSH_SNAPSHOT=replay ./node_modules/.bin/vitest run \
  --config vitest.web.config.ts "$stage/review.e2e.ts" "$@"
