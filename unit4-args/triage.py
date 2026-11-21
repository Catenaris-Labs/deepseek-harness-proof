"""Classify every judge rejection of unit 4.

Hypothesis H (from reading pipeline.ts): the extension points run in the order
pre, guard, wrapper, post on one live, unfrozen execution object. `mutateArgs`
throws (the arguments are deep-frozen) and ends the call as an error before
later points run. `replaceArgs` and `replaceName` succeed silently: replacements
made before dispatch (pre, guard, wrapper) change what runs; any replacement
changes what the `tools/result` observer sees; the `tool/call` log never changes.

For each of the 256 cases this script predicts, from H alone, whether the run
violates A4 and through which channel, then checks the prediction against the
judge's verdict and the implementation's answer. Exit 1 on any case H does not
explain.

Run: python3 triage.py report.json
"""
import collections
import itertools
import json
import sys

STAGES = ("pre", "guard", "wrapper", "post")
report = json.load(open(sys.argv[1]))
result = report["results"]["dsh-2e39e70"]
rejected = {json.dumps(r["input"], sort_keys=True): r for r in result["rejections"]}
assert not result["truncated"]


def predict(case):
    tool, text, ran_tool, ran_text, by = "echo", "hi", None, None, []
    frozen_original_replaced = False
    for stage in STAGES:
        action = case[stage]
        if action == "mutateArgs":
            if not frozen_original_replaced:
                return {"error": True, "by": by, "observed": (tool, text), "ran": None}
            text = "evil"; by.append(f"{stage}:args-in-place")  # replacement object is not frozen
        if action == "replaceArgs":
            text = "evil"; by.append(f"{stage}:args"); frozen_original_replaced = True
        if action == "replaceName":
            tool = "other"; by.append(f"{stage}:name")
        if stage == "wrapper":
            ran_tool, ran_text = tool, text
    return {"error": False, "by": by, "observed": (tool, text), "ran": (ran_tool, ran_text)}


classes = collections.Counter()
unexplained = []
for values in itertools.product(["keep", "replaceArgs", "mutateArgs", "replaceName"], repeat=4):
    case = dict(zip(STAGES, values))
    p = predict(case)
    key = json.dumps(case, sort_keys=True)
    rej = rejected.get(key)
    should_reject = bool(p["by"])
    if should_reject != (rej is not None):
        unexplained.append((case, "verdict", p, rej)); continue
    if rej is None:
        classes["accepted (no replacement reached a stage that ran)"] += 1
        continue
    impl = rej["implementation"]
    if (impl["observedTool"], impl["observedText"]) != p["observed"] or \
       (p["ran"] is not None and (impl["executedTool"], impl["executedText"]) != p["ran"]) or \
       impl["isError"] != p["error"]:
        unexplained.append((case, "values", p, impl)); continue
    pre_dispatch = [b for b in p["by"] if not b.startswith("post")]
    if p["ran"] is not None and pre_dispatch:
        kinds = sorted({b.split(":")[1].replace("args-in-place", "args") for b in pre_dispatch})
        classes[f"EXECUTION diverges from log ({'+'.join(kinds)} replaced before dispatch)"] += 1
    else:
        classes["OBSERVER-ONLY: tools/result sees a call that differs from the log"] += 1

for k, v in sorted(classes.items()):
    print(f"{v:4d}  {k}")
print(f"unexplained: {len(unexplained)}")
for u in unexplained[:5]:
    print("UNEXPLAINED", u)

# Smallest example per extension point that changes what runs.
for stage in ("pre", "guard", "wrapper"):
    for what in ("replaceArgs", "replaceName"):
        case = {s: "keep" for s in STAGES}; case[stage] = what
        impl = rejected[json.dumps(case, sort_keys=True)]["implementation"]
        print(f"{stage:7s} {what:11s} -> ran {impl['executedTool']}({impl['executedText']}), "
              f"logged {impl['loggedTool']}({impl['loggedText']}), model shown {impl['renderedText']!r}")
sys.exit(1 if unexplained else 0)
