"""Serve the Unit 4 runtime certificate's executable semantics on stdin/stdout."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from host_baseline import ROOT

if len(sys.argv) != 2 or sys.argv[1] not in ("original", "patched"):
    raise SystemExit("expected original or patched")
certificates = ROOT / "evidence/shared/certificates"
project = ROOT / "lean/properties/gate/unit4-args"
lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
with tempfile.TemporaryDirectory() as directory:
    program = Path(directory) / "ReplayIdentity.lean"
    program.write_text((certificates / "ToolIdentity.lean").read_text() +
                       (certificates / "ToolIdentityReplay.inc").read_text())
    raise SystemExit(subprocess.run([lake, "env", "lean", "--run", program, sys.argv[1]], cwd=project).returncode)
