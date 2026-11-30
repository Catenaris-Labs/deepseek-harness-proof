"""Run A-tier rule predicates against real tools from each pinned checkout."""
import json
import os
import runpy
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

from host_baseline import ROOT, UPSTREAM, check_checkout, pinned_revision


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
    smh = os.environ.get("SMH", str(ROOT.parent / "semantic-modeling-harness/bin/smh"))
    for reading, expected in [("q1-late", 0), ("q1-early", 600), ("rules", 0), ("q2-denial", 0), ("q2-cancel", 0)]:
        config = directory / "smh.json"
        report = directory / f"{reading}.json"
        config.write_text(json.dumps({
            "domain": "domain.json",
            "implementations": {label: shlex.join([*tsx, "probe.ts", *(["--approval-outcome"] if reading.startswith("q2") else [])])},
            "semantics": shlex.join([binary, "late"]),
            "judge": shlex.join([binary, "judge-" + reading]),
        }))
        run = subprocess.run([smh, "check", config, "--show", "1", "--report", report], cwd=directory)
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
    original = pinned_revision(False)
    build_host = runpy.run_path(str(ROOT / "evidence/shared/check-recorded-cases.py"))["build_host"]
    with tempfile.TemporaryDirectory() as name:
        original_host = build_host(Path(name), False)
        for tag, revision, host in [("original", original, original_host),
                                    ("patched", pinned_revision(True), UPSTREAM)]:
            check_checkout(host, revision)
            label = f"{tag}-{revision[:7]}"
            check_q1(Path(name) / label, host, label)


if __name__ == "__main__":
    main()
