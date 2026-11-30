"""Compare P1–P7 with both documented orderings on each complete PTC trace."""
from collections import Counter
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import tempfile

from host_baseline import ROOT, UPSTREAM, check_checkout, pinned_revision


def category(row):
    i, o = row["input"], row["implementation"]
    if (i["direct"] == "ghost" and o["code"] == "UNKNOWN_TOOL" and not o["programRan"]
            and not o["subs"] and o["policySaw"] == ["ghost"]):
        return "missing root"
    if (i["direct"] == "run_code" and o["programRan"] and len(i["program"]) == 2
            and i["program"][1] == "echo" and i["midway"] in ("hideEcho", "shadowEcho")
            and o["subs"][1] == {"status": "error", "ran": False}
            and o["policySaw"][-1] == "echo*"):
        return "changed child"
    raise ValueError(f"Unexpected PTC rejection: {row}")


def check(tmp, host, label):
    unit = Path("evidence/gate/unit3-ptc")
    directory = tmp / label / unit
    directory.mkdir(parents=True)
    for file in ("package.json", "domain.json", "probe.ts"):
        shutil.copy(ROOT / unit / file, directory)
    helper = Path("evidence/shared/probe-stream.mjs")
    (tmp / label / helper.parent).mkdir()
    shutil.copy(ROOT / helper, tmp / label / helper)
    binary = ROOT / "lean/properties/gate/unit3-ptc/.lake/build/bin/unit3-semantics"
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    ts = shlex.join([str(host / "node_modules/.bin/tsx"), "--tsconfig", str(host / "tsconfig.json"), "probe.ts"])
    for judge, model in [("late", "late"), ("early", "strict")]:
        cfg = directory / "smh.json"
        cfg.write_text(json.dumps(dict(domain="domain.json", implementations={label: ts},
                                       semantics=shlex.join([str(binary), model]),
                                       judge=shlex.join([str(binary), "judge-" + judge]))))
        report = directory / "report.json"
        run = subprocess.run([smh, "check", cfg, "--show", "2", "--report", report], cwd=directory)
        data = json.loads(report.read_text())
        r = data["results"][label]
        rows = r["rejections"]
        counts = Counter(category(row) for row in rows)
        expected = {"missing root": 2496, "changed child": 144} if judge == "early" else {}
        if (counts != expected or data["run"]["cases"] != 7488 or r["knownCount"] or r["truncated"]
                or len(rows) != r["rejectionCount"] or r["mismatchCount"] != len(rows)
                or {x["id"] for x in rows} != {x["id"] for x in r["mismatches"]}
                or run.returncode != int(bool(expected))):
            raise ValueError(f"{label} PTC {judge}: {counts}, {r['mismatchCount']} model differences")
        print(f"{label} PTC {judge}: {len(rows)}/7488 rejected; {dict(counts)}", flush=True)


if __name__ == "__main__":
    build = runpy.run_path(str(ROOT / "evidence/shared/check-recorded-cases.py"))["build_host"]
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        for patched in (False, True):
            rev = pinned_revision(patched)
            host = UPSTREAM if patched else build(tmp, False)
            check_checkout(host, rev)
            check(tmp, host, ("patched-" if patched else "original-") + rev[:7])
