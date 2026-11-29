"""Compare the explicit-discard crash on the pinned Host and on the same Host without the discard record."""
import argparse
import os
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path


def main():
    unit = Path(__file__).resolve().parents[1]
    shared_dir = unit.parents[1] / "shared"
    sys.path.insert(0, str(shared_dir))
    shared = runpy.run_path(str(shared_dir / "check-recorded-cases.py"))
    parser = argparse.ArgumentParser()
    parser.add_argument("--patched-host", type=Path)
    args = parser.parse_args()
    suite = "optional-discard/discard-crash.e2e.ts"
    with tempfile.TemporaryDirectory(prefix="claim-discard-") as directory:
        # Match the full suite's lock order when a standalone run uses the same cache.
        fixed = args.patched_host.resolve() if args.patched_host else shared["build_host"](Path(directory), True)
        control_dir = Path(directory) / "without-discard"
        control_dir.mkdir()
        previous = shared["build_host"](control_dir, True, patch=shared["WITHOUT_DISCARD"])
        shared["check_claim_crash"](previous, suite)
        print("explicit discard: Host without the discard record restored both IDs", flush=True)
        shared["check_claim_crash"](fixed, suite, durable=True)
        subprocess.run(["node", "--import", previous / "node_modules/tsx/dist/loader.mjs",
                        unit / "optional-discard/legacy-reader.mjs", fixed / shared["CRASH_LOGS"]],
                       cwd=previous, env={**os.environ, "TSX_TSCONFIG_PATH": str(previous / "tsconfig.json")},
                       check=True)
        print("explicit discard: two cold opens and partial repair prefixes kept both IDs discarded", flush=True)


if __name__ == "__main__":
    main()
