"""Compare both Q3 readings with the real 256-case Unit 4 argument fixture."""
from collections import Counter
import json
from pathlib import Path
import os
import runpy
import shlex
import shutil
import subprocess
import tempfile

from host_baseline import ROOT, UPSTREAM, check_checkout, pinned_revision

UNIT = Path("evidence/gate/unit4-args")


def cases(report):
    return {row["id"]: (row["input"], row["implementation"]) for row in report["rejections"]}


def stage(tmp, host, label, unit):
    directory = tmp / label / unit
    directory.mkdir(parents=True)
    for file in ("package.json", "domain.json", "probe.ts"):
        shutil.copy(ROOT / unit / file, directory)
    helper = Path("evidence/shared/probe-stream.mjs")
    (tmp / label / helper.parent).mkdir(exist_ok=True)
    shutil.copy(ROOT / helper, tmp / label / helper)
    return directory, shlex.join([str(host / "node_modules/.bin/tsx"), "--tsconfig", str(host / "tsconfig.json"), "probe.ts"])


def check(tmp, host, label, patched, known):
    directory, ts = stage(tmp, host, label, UNIT)
    binary = ROOT / "lean/properties/gate/unit4-args/.lake/build/bin/unit4-judge"
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    for reading in ("frozen", "transform"):
        cfg = directory / "smh.json"
        cfg.write_text(json.dumps({"domain": "domain.json", "implementations": {label: ts},
                                   "judge": shlex.join([str(binary), "judge-" + reading])}))
        report = directory / "report.json"
        run = subprocess.run([smh, "check", cfg, "--show", "1", "--report", report], cwd=directory)
        data = json.loads(report.read_text())
        r = data["results"][label]
        rows = cases(r)
        expected = 0 if patched else (170 if reading == "frozen" else 39)
        if (run.returncode != int(expected > 0) or data["run"]["cases"] != 256 or r["truncated"]
                or r["knownCount"] or len(rows) != expected or r["rejectionCount"] != expected
                or any(known.get(k) != observation for k, observation in rows.items())):
            raise ValueError(f"{label} {reading}: unexpected execution or audit result")
        if not patched and reading == "transform":
            guards = Counter(i["guard"] for i, _ in rows.values())
            expected_ids = [16, 17, 18, 19, 28, 29, 30, 31, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 208, 209, 210, 211, 220, 221, 222, 223]
            if sorted(rows) != expected_ids or guards != {"replaceName": 23, "replaceArgs": 16}:
                raise ValueError(f"{label} transform: unexpected guard effects {guards}")
        print(f"{label} Q3 {reading}: {len(rows)}/256 rejected", flush=True)


def check_side(tmp, host, label):
    directory, ts = stage(tmp, host, label, Path("evidence/gate/side-lookup"))
    binary = ROOT / "lean/properties/gate/side-lookup/.lake/build/bin/side-judge"
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    for reading in ("documented", "prepared"):
        cfg = directory / "smh.json"
        cfg.write_text(json.dumps({"domain": "domain.json", "implementations": {label: ts},
                                   "semantics": shlex.join([str(binary), "semantics"]),
                                   "judge": shlex.join([str(binary), "judge-" + reading])}))
        report = directory / "report.json"
        run = subprocess.run([smh, "check", cfg, "--show", "1", "--report", report], cwd=directory)
        data = json.loads(report.read_text())
        r = data["results"][label]
        observed = set()
        for row in r["rejections"]:
            i, o = row["input"], row["implementation"]
            if i["withToolSet"] or o != {"ran": "v2", "renderedBy": "v2", "code": None, "isError": False}:
                raise ValueError(f"{label} unexpected side-lookup observation {row}")
            observed.add((i["change"], i["when"]))
        expected = {(c,t) for c in ("replace","shadow") for t in ("pre","guard","wrapper")} if reading == "prepared" else set()
        if (run.returncode != int(bool(expected)) or data["run"]["cases"] != 32 or r["truncated"]
                or r["mismatchCount"] or r["knownCount"] or observed != expected or r["rejectionCount"] != len(expected)):
            raise ValueError(f"{label} unexpected side-lookup {reading}: {observed}")
        print(f"{label} side-lookup {reading}: {len(expected)}/32 rejected, 0 model differences", flush=True)


if __name__ == "__main__":
    # Compare individual inputs and observations after adjudication. smh runs
    # without --baseline so the full refusal set remains visible in the report.
    known = cases(json.loads((ROOT / UNIT / "baseline.json").read_text())["results"]["dsh-2e39e70"])
    build = runpy.run_path(str(ROOT / "evidence/shared/check-recorded-cases.py"))["build_host"]
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        for patched in (False, True):
            rev = pinned_revision(patched)
            host = UPSTREAM if patched else build(tmp, False)
            check_checkout(host, rev)
            label = ("patched-" if patched else "original-") + rev[:7]
            check(tmp, host, label, patched, known)
            check_side(tmp, host, label)
