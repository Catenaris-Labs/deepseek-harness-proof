"""Run A-tier rule predicates against real tools from each pinned checkout."""
from collections import Counter
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

from a_judge_hosts import judge_hosts
from host_baseline import ROOT


SMH = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
sys.path.insert(0, str(SMH.parents[1]))
from smh.domain import Domain
from smh.runner import run_subject


def record_q2(directory, probe, label):
    # Count from the same real answers supplied to both judges, including accepted cases.
    domain = Domain.load(str(directory / "domain.json"))
    cases = list(domain.cases())
    answers = run_subject(probe, cases, cwd=str(directory))
    decisions = Counter()
    without_service = 0
    record = directory / "q2.jsonl"
    with record.open("w") as stream:
        for case in cases:
            answer = answers[case["id"]]
            stream.write(json.dumps({**answer, "input": case["input"]}) + "\n")
            i, o = case["input"], answer["output"]
            if i["abort"] == "approval":
                if o["asked"]:
                    decisions[o["effectiveApproval"]] += 1
                elif i["pre"] == "ask" and i["hasAgent"] and i["approval"] is None:
                    without_service += 1
    print(f"{label} Q2 abort=approval: asked=true {sum(decisions.values())}, "
          f"effectiveApproval=cancelled {decisions['cancelled']}, "
          f"effectiveApproval=rejected {decisions['rejected']}, ask without service {without_service}", flush=True)
    if decisions != {"cancelled": 240}:
        raise ValueError(f"{label}: reassess Q2 priority coverage; observed decisions {dict(decisions)}")
    return {"cases": record.name, "recorded": label, "compareErrors": domain.compare_errors,
            "observe": domain.observe}


def check_q1(stage, host, label):
    unit = Path("evidence/gate/unit1-gate")
    directory = stage / unit
    directory.mkdir(parents=True)
    shutil.copy(ROOT / unit / "probe.ts", directory)
    shutil.copy(ROOT / unit / "domain.json", directory)
    helper = Path("evidence/shared/probe-stream.mjs")
    (stage / helper.parent).mkdir(parents=True)
    shutil.copy(ROOT / helper, stage / helper)
    tsx = [str(host / "node_modules/.bin/tsx"), "--tsconfig", str(host / "tsconfig.json")]
    # Verify resolution from the probe's directory; using a checkout's CLI alone is insufficient.
    resolver = directory / "resolve.cts"
    resolver.write_text("console.log(require.resolve('@deepseek-ai/dsh-tools'))\n")
    source = Path(subprocess.check_output([*tsx, resolver], cwd=directory, text=True).strip()).resolve()
    if host.resolve() not in source.parents:
        raise ValueError(f"{label}: loaded {source} outside {host}")
    binary = str(ROOT / "lean/properties/gate/unit1-gate/.lake/build/bin/unit1-semantics")
    live = {"domain": "domain.json", "implementations": {label: shlex.join([*tsx, "probe.ts"])}}
    q2 = record_q2(directory, shlex.join([*tsx, "probe.ts", "--approval-outcome"]), label)
    for reading, expected in [("q1-late", 0), ("q1-early", 600), ("rules", 0), ("q2-denial", 0), ("q2-cancel", 0)]:
        config = directory / "smh.json"
        report = directory / f"{reading}.json"
        config.write_text(json.dumps({
            **(q2 if reading.startswith("q2") else live),
            "semantics": shlex.join([binary, "late"]),
            "judge": shlex.join([binary, "judge-" + reading]),
        }))
        run = subprocess.run([SMH, "check", config, "--show", "1", "--report", report], cwd=directory)
        data = json.loads(report.read_text())
        result = data["results"][label]
        rows = result["rejections"]
        if (run.returncode != int(expected > 0) or data["run"]["cases"] != 21000
                or result["mismatchCount"] or result["knownCount"] or result["truncated"]
                or result["rejectionCount"] != expected or len(rows) != expected
                or len({row["id"] for row in rows}) != expected):
            raise ValueError(f"{label} gate {reading}: unexpected result ({result['mismatchCount']} "
                             f"model differences, {result['rejectionCount']} rejections)")
        for row in rows:
            i, o = row["input"], row["implementation"]
            if (i["tool"], i["pre"]) != ("ghost", "ask") or o["asked"] is not True or o["runs"] is not False:
                raise ValueError(f"{label} gate {reading}: unexpected rejection {row}")
        print(f"{label} gate {reading}: {expected}/21000 rejected, 0 model differences", flush=True)


def main():
    with tempfile.TemporaryDirectory() as name:
        for _, label, host in judge_hosts(Path(name)):
            check_q1(Path(name) / label, host, label)


if __name__ == "__main__":
    main()
