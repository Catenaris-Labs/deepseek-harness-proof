#!/bin/sh
set -eu

unit_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
upstream_dir=$(CDPATH='' cd -- "${DSH_UNIT24_UPSTREAM:-$unit_dir/../../../upstream}" && pwd)
(cd "$unit_dir/../../../lean/properties/isolation/unit24-web-identity" && lake build)

stage=$(mktemp -d "$upstream_dir/apps/web/tests/web-identity-proof.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
cp -- "$unit_dir/web-identity.e2e.ts" "$stage/"

cd -- "$upstream_dir"
DSH_SNAPSHOT=replay DSH_UNIT24_JUDGE="$unit_dir/../../../lean/properties/isolation/unit24-web-identity/.lake/build/bin/unit24-judge" \
  ./node_modules/.bin/vitest run --config vitest.web.config.ts "$(basename -- "$stage")/web-identity.e2e.ts" "$@"
