"""Exercise the shared probe writer with smh's actual subject runner."""
import os
from pathlib import Path
import shlex
import sys
import tempfile

support = Path(__file__).resolve().parent
smh_root = Path(os.environ.get("SMH_ROOT", support.parents[2] / "semantic-modeling-harness"))
sys.path.insert(0, str(smh_root.resolve()))
from smh.runner import run_subject, SubjectError

with tempfile.TemporaryDirectory() as scratch:
    probe = Path(scratch) / "probe.mjs"
    probe.write_text(f"""
import {{ serveProbe }} from '{(support / 'probe-stream.mjs').as_uri()}'
await serveProbe(async input => {{
  if (input === 'wait') await new Promise(resolve => setTimeout(resolve, 60000))
  if (input === 'error') throw new TypeError('irrelevant detail')
  return input
}})
""")
    command = shlex.join(["node", str(probe)])
    answered = {"id": 1, "input": "error"}
    pending = {"id": 2, "input": "wait"}
    if run_subject(command, [answered])[1]["error"] != "TypeError":
        raise ValueError("probe did not report the exception class")
    try:
        run_subject(command, [answered, pending], timeout=2)
    except SubjectError as error:
        if error.kind != "timeout" or error.case != pending or "answered 1 of 2" not in str(error):
            raise
    else:
        raise ValueError("the second case should still be pending")
    print("smh received the first exception class before the second case timed out")
