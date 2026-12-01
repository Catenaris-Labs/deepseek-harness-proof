"""Run the model and the independent judge of each domain unit on both pinned checkouts.

Each unit's probe directory is copied into a staging tree so that its package
imports resolve inside the checkout under test. The staged `upstream` entry
links to that checkout, so a probe's relative imports of test helpers resolve
to the same version.
"""
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

from a_judge_hosts import judge_hosts
from host_baseline import ROOT

SMH = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()

# unit directory, Lean executable, cases, expected (model differences, judge rejections) per checkout
UNITS = [
    ("evidence/approval/unit5-approval-binding",
     "lean/properties/approval/unit5-approval-binding/.lake/build/bin/unit5-semantics", 576,
     {"original": (0, 0), "patched": (0, 0)}),
    ("evidence/isolation/unit6-sandbox-failure",
     "lean/properties/isolation/unit6-sandbox-failure/.lake/build/bin/unit6-semantics", 27,
     {"original": (0, 0), "patched": (0, 0)}),
    ("evidence/isolation/unit7-session-isolation",
     "lean/properties/isolation/unit7-session-isolation/.lake/build/bin/unit7-semantics", 24,
     {"original": (0, 0), "patched": (0, 0)}),
    ("evidence/isolation/unit8-network-isolation",
     "lean/properties/isolation/unit8-network-isolation/.lake/build/bin/unit8-semantics", 80,
     {"original": (0, 0), "patched": (0, 0)}),
]
SKIP = {"report.json", "smh.json", "mutate.json", "mutate.log"}


def stage(directory, host, unit):
    target = directory / unit
    target.mkdir(parents=True)
    for item in (ROOT / unit).iterdir():
        if item.is_file() and item.name not in SKIP and not item.name.startswith("mutate."):
            shutil.copy(item, target)
    helper = directory / "evidence/shared/probe-stream.mjs"
    if not helper.exists():
        helper.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / "evidence/shared/probe-stream.mjs", helper)
    link = directory / "upstream"
    if not link.exists():
        link.symlink_to(host.resolve(), target_is_directory=True)
    return target


def check(directory, host, label, which):
    tsx = [str(host / "node_modules/.bin/tsx"), "--tsconfig", str(host / "tsconfig.json")]
    for unit, exe, cases, expected in UNITS:
        target = stage(directory, host, unit)
        resolver = target / "resolve.cts"
        resolver.write_text("console.log(require.resolve('@deepseek-ai/dsh-session'))\n")
        source = Path(subprocess.check_output([*tsx, resolver], cwd=target, text=True).strip()).resolve()
        resolver.unlink()
        if host.resolve() not in source.parents:
            raise ValueError(f"{label} {unit}: loaded {source} outside {host}")
        binary = str(ROOT / exe)
        config = target / "smh.json"
        config.write_text(json.dumps({
            "domain": "domain.json",
            "implementations": {label: shlex.join([*tsx, "probe.ts"])},
            "semantics": binary,
            "judge": shlex.join([binary, "judge"]),
        }))
        report = target / "report.json"
        env = {**os.environ, "DSH_UNIT7_FIXTURE_PARENT": str(ROOT / "evidence/isolation/unit7-session-isolation")}
        run = subprocess.run([SMH, "check", config, "--show", "1", "--report", report], cwd=target, env=env)
        data = json.loads(report.read_text())
        result = data["results"][label]
        differences, rejections = expected[which]
        if (run.returncode not in (0, 1) or data["run"]["cases"] != cases or result["truncated"]
                or result["mismatchCount"] != differences or result["rejectionCount"] != rejections):
            raise ValueError(f"{label} {unit}: {result['mismatchCount']} model differences, "
                             f"{result['rejectionCount']} judge rejections on {data['run']['cases']} cases")
        print(f"{label} {Path(unit).name}: {cases} cases, {differences} model differences, "
              f"{rejections} judge rejections", flush=True)


def main():
    with tempfile.TemporaryDirectory() as name:
        for patched, label, host in judge_hosts(Path(name)):
            check(Path(name) / label, host, label, "patched" if patched else "original")


if __name__ == "__main__":
    main()
