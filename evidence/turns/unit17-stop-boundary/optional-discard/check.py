"""Compare the explicit-discard crash on the proof baseline and its optional overlay."""
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


def main():
    unit = Path(__file__).resolve().parents[1]
    shared_dir = unit.parents[1] / "shared"
    sys.path.insert(0, str(shared_dir))
    shared = runpy.run_path(str(shared_dir / "check-recorded-cases.py"))
    with tempfile.TemporaryDirectory(prefix="claim-discard-") as directory:
        host = shared["build_host"](Path(directory), True)
        suite = "optional-discard/discard-crash.e2e.ts"
        shared["check_claim_crash"](host, suite)
        print("baseline: explicit discard before turn/end restored both claimed IDs", flush=True)
        subprocess.run(["git", "apply", unit / "fix-durable-claim-discard.diff"], cwd=host, check=True)
        bin_dir = host / "node_modules/.bin"
        env = {**os.environ, "PATH": str(bin_dir) + os.pathsep + os.environ["PATH"]}
        subprocess.run([bin_dir / "pnpm", "run", "build:artifacts"], cwd=host, env=env, check=True)
        suites = ["packages/core/agent-loop", "packages/core/session", "packages/core/agent",
                  "packages/acp", "packages/subagent", "packages/goal", "packages/api/session-controller"]
        subprocess.run([bin_dir / "vitest", "run", "--no-cache", *suites], cwd=host, check=True)
        shared["check_claim_crash"](host, suite, durable=True)
        print("optional patch: no discarded ID restored across two cold opens or recorded decision prefixes")


if __name__ == "__main__":
    main()
