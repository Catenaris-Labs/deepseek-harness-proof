"""Serve a Lean entry point whose inputs or outputs are not JSON objects to smh.

Usage: lean-ops-adapter.py [--ops] [--steps-output] BINARY [ARG...]
--ops    a request's input `{"ops": [...]}` reaches BINARY as the list itself.
--steps-output  BINARY's output list returns as `{"steps": [...]}`.
Without --steps-output, an output that is not an object returns as `{"value": ...}`.
Only the representation changes.
"""
import json
import subprocess
import sys
import threading

args = sys.argv[1:]
ops = "--ops" in args
steps = "--steps-output" in args
command = [a for a in args if a not in ("--ops", "--steps-output")]
child = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)


def forward():
    # The Lean entry point may answer only after reading its whole input.
    for line in sys.stdin:
        if not line.strip():
            continue
        request = json.loads(line)
        if ops and "input" in request:
            request["input"] = request["input"]["ops"]
        child.stdin.write(json.dumps(request) + "\n")
        child.stdin.flush()
    child.stdin.close()


threading.Thread(target=forward, daemon=True).start()
for line in child.stdout:
    answer = json.loads(line)
    if "output" in answer:
        out = answer["output"]
        if steps:
            answer["output"] = {"steps": out}
        elif not isinstance(out, dict):
            answer["output"] = {"value": out}
    sys.stdout.write(json.dumps(answer) + "\n")
    sys.stdout.flush()
sys.exit(child.wait())
