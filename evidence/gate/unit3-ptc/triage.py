"""Classify every difference between the strict model and the code (unit 3).

Hypothesis Q1' (from unit 1's Q1 and createExecution in pipeline.ts): a call
whose name has no executable registration is not refused up front; it passes
policy, approval and guards and only then fails as UNKNOWN_TOOL. Under PTC this
reaches two places: (a) a direct call to an unregistered name, and (b) a program
call to `echo` after a mid-program restriction or same-name replacement ended
its admitted registration. Everything else must
agree with the strict model.

Run: python3 triage.py report.strict.json
"""
import collections
import json
import sys

report = json.load(open(sys.argv[1]))
result = report["results"]["dsh-2e39e70"]
assert not result["truncated"]
classes = collections.Counter()
unexplained = []
for m in result["mismatches"]:
    i, impl, spec = m["input"], m["implementation"], m["semantics"]
    late_direct = i["direct"] == "ghost"
    late_sub = (i["direct"] == "run_code" and i["midway"] in ("hideEcho", "shadowEcho")
                and len(i["program"]) == 2 and i["program"][1] == "echo")
    ran_differs = [s["ran"] for s in impl["subs"]] != [s["ran"] for s in spec["subs"]]
    if ran_differs or impl["programRan"] != spec["programRan"]:
        unexplained.append(m); continue
    if late_direct and impl["policySaw"] == ["ghost"]:
        classes["(a) direct call to an unregistered name passes policy/guards, then UNKNOWN_TOOL"] += 1
    elif late_sub and impl["policySaw"].count("echo*") == spec["policySaw"].count("echo*") + 1:
        asked = "asked approval" if impl["asked"] != spec["asked"] else "no approval asked"
        classes[f"(b) {i['midway']} echo sub-call passes policy/guards ({asked})"] += 1
    else:
        unexplained.append(m)
for k, v in sorted(classes.items()):
    print(f"{v:5d}  {k}")
print(f"total {result['mismatchCount']}, unexplained {len(unexplained)}")
if not unexplained:
    print("in every difference, the same tool bodies ran as under the strict model")
for u in unexplained[:3]:
    print("UNEXPLAINED", json.dumps(u)[:800])
sys.exit(1 if unexplained else 0)
