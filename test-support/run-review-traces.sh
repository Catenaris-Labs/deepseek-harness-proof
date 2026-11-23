#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
for n in 10 11 12 16; do (cd "$root"/*/unit"$n"-*/lean && lake build); done
cd "$root/upstream"
stage=$(mktemp -d apps/web/tests/review-traces.XXXXXX)
trap 'rm -f -- "$stage/review.e2e.ts" "$stage/compare-predictions.mjs"; rmdir -- "$stage"' EXIT
cp "$root/test-support/review-traces.e2e.ts" "$stage/review.e2e.ts"
cp "$root/test-support/compare-predictions.mjs" "$stage/"
DSH_PROOF_ROOT="$root" DSH_SNAPSHOT=replay ./node_modules/.bin/vitest run \
  --config vitest.web.config.ts "$stage/review.e2e.ts" "$@"
