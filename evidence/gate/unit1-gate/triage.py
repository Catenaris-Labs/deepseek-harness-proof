"""Classify every mismatch in the strict-model report (unit 1).

A mismatch is classified Q1 when the input names the unregistered tool `ghost`
and the `late` model (unknown tool fails only at dispatch) gives exactly the
implementation's answer. Anything else is UNEXPLAINED and makes the script exit 1.

Run: python3 triage.py report.strict.json
"""
import collections
import json
import subprocess
import sys

report = json.load(open(sys.argv[1]))
result = report["results"]["dsh-2e39e70"]
if result["truncated"]:
    sys.exit("report truncated: rerun with a smaller domain")
mismatches = result["mismatches"]

lines = "".join(json.dumps({"id": n, "input": m["input"]}) + "\n" for n, m in enumerate(mismatches))
late = subprocess.run(["../../../lean/properties/gate/unit1-gate/.lake/build/bin/unit1-semantics", "late"], input=lines,
                      capture_output=True, text=True, check=True).stdout
late_out = {}
for line in late.splitlines():
    a = json.loads(line)
    late_out[a["id"]] = a["output"]

classes = collections.Counter()
detail = collections.Counter()
unexplained = []
for n, m in enumerate(mismatches):
    impl = m["implementation"]
    if m["input"]["tool"] == "ghost" and late_out[n] == impl:
        classes["Q1"] += 1
        if impl["asked"]:
            detail["Q1: approval asked for a nonexistent tool"] += 1
        elif impl["guardsCalled"] > 0:
            detail["Q1: guards called for a nonexistent tool"] += 1
        else:
            detail[f"Q1: ends as {impl['code']} instead of UNKNOWN_TOOL"] += 1
    else:
        unexplained.append(m)

print(f"{len(mismatches)} mismatches: {dict(classes)}, unexplained {len(unexplained)}")
for k, v in sorted(detail.items()):
    print(f"  {v:5d}  {k}")
for m in unexplained[:5]:
    print("UNEXPLAINED", json.dumps(m["input"]))
sys.exit(1 if unexplained else 0)
