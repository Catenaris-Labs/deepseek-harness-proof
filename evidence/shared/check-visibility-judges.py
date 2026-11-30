"""Check every step of every valid unit 2 input against each reading of V1–V9."""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

from host_baseline import ROOT, UPSTREAM, pinned_revision, check_checkout

SMH = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
sys.path.insert(0, str(SMH.parents[1]))
from smh.domain import Domain
from smh.precondition import Precondition, Stats, valid_batches
from smh.runner import run_subject


def only_child_view_changed(result, reading):
    """Q4 affects inherited names in B (including restriction validity and its snapshot).
    Q5 changes only B's visible preset registration and its snapshot."""
    for row in result["mismatches"]:
        actual = row["implementation"]["steps"]
        expected = row["semantics"]["steps"]
        if len(actual) != len(expected):
            return False
        keys = {"B", "snapB", "error"} if reading == "flat" else {"B", "snapB"}
        for a, e in zip(actual, expected):
            if any(a[k] != e[k] for k in a.keys() - keys):
                return False
            if a["error"] != e["error"] and {a["error"], e["error"]} != {None, "unknown"}:
                return False
    return True


def check(directory, host, label):
    directory.mkdir(parents=True)
    unit = ROOT / "evidence/gate/unit2-visibility"
    probe = directory / "evidence/gate/unit2-visibility"
    probe.mkdir(parents=True)
    for name in ("package.json", "probe.ts"):
        shutil.copy(unit / name, probe)
    helper = Path("evidence/shared/probe-stream.mjs")
    (directory / helper.parent).mkdir()
    shutil.copy(ROOT / helper, directory / helper)
    exe = ROOT / "lean/properties/gate/unit2-visibility/.lake/build/bin/unit2-semantics"
    domain = Domain.load(str(unit / "domain.json"))
    ts = shlex.join([str(host / "node_modules/.bin/tsx"), "--tsconfig", str(host / "tsconfig.json"), "probe.ts"])
    pre = Precondition(shlex.join([str(exe), "precondition"]), domain, str(probe), 600)
    stats = Stats()
    readings = {"chain": 0, "flat": 0, "own-exempt": 0}
    total = 0
    # smh caps stored failures at 10,000. Keep complete reports for each partition.
    for cases in valid_batches(pre, domain.cases(), 9000, True, stats):
        actual = run_subject(ts, cases, cwd=str(probe))
        record = directory / "cases.jsonl"
        with record.open("w") as stream:
            for case in cases:
                answer = actual[case["id"]]
                stream.write(json.dumps({**answer, "input": case["input"]}) + "\n")
        total += len(cases)
        for reading in readings:
            cfg = directory / "smh.json"
            cfg.write_text(json.dumps({"cases": record.name, "recorded": label,
                                       "compareErrors": True, "observe": ["steps"],
                                       "semantics": shlex.join([str(exe), reading]),
                                       "judge": shlex.join([str(exe), "judge-" + reading])}))
            report = directory / "report.json"
            run = subprocess.run([SMH, "check", cfg, "--report", report, "--show", "1"],
                                 stdout=subprocess.PIPE, text=True)
            if run.returncode not in (0, 1):
                raise RuntimeError(run.stdout)
            r = json.loads(report.read_text())["results"][label]
            missed = {x["id"] for x in r["mismatches"]}
            rejected = {x["id"] for x in r["rejections"]}
            if (r["truncated"] or len(missed) != r["mismatchCount"] or len(rejected) != r["rejectionCount"]
                    or missed != rejected or (reading == "chain" and rejected)
                    or not only_child_view_changed(r, reading)):
                raise ValueError(f"{label} {reading}: unexpected rejection or model difference\n{run.stdout}")
            readings[reading] += len(rejected)
    print(f"{label} V1–V9: {total} valid inputs, judge rejections {readings}", flush=True)
    if total != 89063 or readings != {"chain": 0, "flat": 12320, "own-exempt": 542}:
        raise ValueError("visibility counts changed")


if __name__ == "__main__":
    import runpy
    build = runpy.run_path(str(ROOT / "evidence/shared/check-recorded-cases.py"))["build_host"]
    with tempfile.TemporaryDirectory() as tmp:
        for patched in (False, True):
            rev = pinned_revision(patched)
            host = UPSTREAM if patched else build(Path(tmp), False)
            check_checkout(host, rev)
            label = ("patched-" if patched else "original-") + rev[:7]
            check(Path(tmp) / label, host, label)
