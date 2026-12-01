"""Run a Vitest suite as one smh subject.

smh writes `{"id", "input"}` lines on standard input and expects one answer per id on
standard output. Vitest owns both streams, so this wrapper lists the inputs in a
requests file, runs COMMAND with `SMH_MODE=serve` (see `compare-predictions.mjs`), and
answers each id from the recorded `{input, output}` or `{input, error}` rows. An input
the suite did not answer is reported as an error naming the suite's exit status.

Usage: e2e-implementation.py FLAG COMMAND [ARG ...]
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def stable(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def canonical(value):
    return {"ops": value} if isinstance(value, list) else value


def main():
    flag, command = sys.argv[1], sys.argv[2:]
    requests = [json.loads(line) for line in sys.stdin if line.strip()]
    with tempfile.TemporaryDirectory(prefix="smh-e2e-") as name:
        listed, answers = Path(name) / "requests.jsonl", Path(name) / "answers.jsonl"
        listed.write_text("".join(json.dumps(r["input"]) + "\n" for r in requests))
        answers.touch()
        run = subprocess.run(command, stdout=sys.stderr, stderr=sys.stderr, env={
            **os.environ, "SMH_MODE": "serve", "SMH_FLAG": flag,
            "SMH_REQUESTS": str(listed), "SMH_RECORD": str(answers)})
        rows = {}
        for line in answers.read_text().splitlines():
            row = json.loads(line)
            rows[stable(canonical(row["input"]))] = row
    if requests and not rows:
        # Nothing ran (a build or the suite's setup failed): a crash, not an answer.
        sys.exit(f"the suite answered no input and exited {run.returncode}")
    for r in requests:
        row = rows.get(stable(canonical(r["input"])))
        if row is None:
            answer = {"id": r["id"], "error": f"no answer: the suite exited {run.returncode}"}
        elif "error" in row:
            answer = {"id": r["id"], "error": row["error"]}
        else:
            answer = {"id": r["id"], "output": row["output"]}
        print(json.dumps(answer), flush=True)


if __name__ == "__main__":
    main()
