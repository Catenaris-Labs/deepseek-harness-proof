"""Check component comparisons of units 9–52 with smh on both pinned checkouts.

For each registered comparison the script runs once in record mode (it still compares
every answer with the Lean model itself) and writes smh recorded cases. smh then checks
those cases and a live run of the same script in probe mode against the semantic model
and the unit's independent rule judge. A further reading of an ambiguous rule runs as a
judge alone; its rejections must have the stated count on each checkout and satisfy the
stated shape, so any change in them fails the check.

The staging tree mirrors the repository: the unit directory and `evidence/shared` are
copied, `lean` links to this repository and `upstream` links to the checkout under test.
"""
import argparse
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
ADAPTER = ROOT / "evidence/shared/lean-ops-adapter.py"


def admitted_then_invalid(row):
    """Unit 13 strict D4: an invalid retry after its request ID was admitted, answered as accepted."""
    admitted = False
    for op, step in zip(row["input"]["ops"], row["implementation"]["steps"]):
        if op == "invalidA" and admitted and step["result"] == "accepted":
            return True
        admitted = admitted or step["insertions"][0] > 0
    return False


# Each comparison: the unit directory, its script and Lean flag, the Lean binary, how the
# adapter wraps the model's representation, the judge entry for the governing reading,
# the number of recorded cases, and further readings with their expected rejections.
COMPARISONS = {
    "9": dict(unit="evidence/approval/unit9-web-approval", script="compare-gateway.mjs", flag="--steps",
              binary="lean/properties/approval/unit9-web-approval/.lake/build/bin/unit9-judge",
              adapter=["--ops", "--steps-output"], judge="judge-gateway", cases=160),
    "13": dict(unit="evidence/turns/unit13-prompt-dedup", script="compare-admission.mjs", flag="--steps",
               binary="lean/properties/turns/unit13-prompt-dedup/.lake/build/bin/unit13-judge",
               adapter=["--steps-output"], judge="judge-admission", cases=204,
               readings={"judge-admission-strict": ({"original": 20, "patched": 20}, admitted_then_invalid)}),
}


def stage(directory, host, unit):
    if not (directory / "upstream").exists():
        directory.mkdir(parents=True, exist_ok=True)
        (directory / "upstream").symlink_to(host.resolve(), target_is_directory=True)
        (directory / "lean").symlink_to(ROOT / "lean", target_is_directory=True)
        shutil.copytree(ROOT / "evidence/shared", directory / "evidence/shared",
                        ignore=shutil.ignore_patterns("__pycache__"))
    target = directory / unit
    if not target.exists():
        shutil.copytree(ROOT / unit, target, ignore=shutil.ignore_patterns("mutate.*", "*.log"))
    return target


def node_command(host, script, flag, mode):
    loader = host / "node_modules/tsx/dist/loader.mjs"
    return ["env", f"SMH_MODE={mode}", f"SMH_FLAG={flag}", f"TSX_TSCONFIG_PATH={host / 'tsconfig.json'}",
            "node", "--import", str(loader), script]


def semantics_command(c):
    lean = str(ROOT / c["binary"])
    return ["python3", str(ADAPTER), *c["adapter"], lean, c["flag"]] if c["adapter"] else [lean, c["flag"]]


def config_for(name, label, host, cases_file, judge=None, live=True):
    c = COMPARISONS[name]
    config = {"cases": cases_file, "recorded": "recorded-" + label, "compareErrors": True,
              "semantics": shlex.join(semantics_command(c)),
              # Rule judges read the smh representation directly.
              "judge": shlex.join([str(ROOT / c["binary"]), judge or c["judge"]])}
    if "--steps-output" in c["adapter"]:
        config["observe"] = ["steps"]
    if live:
        config["implementations"] = {"live-" + label: shlex.join(node_command(host, c["script"], c["flag"], "probe"))}
    return config


def smh_check(target, config, args=()):
    report = target / "report.json"
    run = subprocess.run([SMH, "check", config, "--show", "1", "--report", report, *args], cwd=target,
                         stdout=subprocess.PIPE, text=True)
    if run.returncode not in (0, 1):
        raise RuntimeError(run.stdout)
    return json.loads(report.read_text())


def check(directory, host, label, which, names):
    for name in names:
        c = COMPARISONS[name]
        target = stage(directory, host, c["unit"])
        tag = c["flag"].replace("-", "_")
        cases = target / f"cases{tag}.jsonl"
        cases.unlink(missing_ok=True)
        subprocess.run(node_command(host, c["script"], c["flag"], "record"), cwd=target,
                       env={**os.environ, "SMH_RECORD": str(cases)}, check=True, stdout=subprocess.DEVNULL)
        config = target / f"smh{tag}.json"
        config.write_text(json.dumps(config_for(name, label, host, cases.name)))
        data = smh_check(target, config)
        for subject, result in data["results"].items():
            if (data["run"]["cases"] != c["cases"] or result["truncated"]
                    or result["mismatchCount"] or result["rejectionCount"]):
                raise ValueError(f"unit {name} {subject}: {result['mismatchCount']} model differences, "
                                 f"{result['rejectionCount']} judge rejections on {data['run']['cases']} cases")
        print(f"{label} unit {name}: {c['cases']} recorded and live cases, 0 model differences, "
              f"0 judge rejections", flush=True)
        for judge, (expected, shape) in c.get("readings", {}).items():
            config.write_text(json.dumps(config_for(name, label, host, cases.name, judge, live=False)))
            result = smh_check(target, config, ["--semantics", ""])["results"]["recorded-" + label]
            rows = result["rejections"]
            if (result["rejectionCount"] != expected[which] or result["truncated"]
                    or len(rows) != expected[which] or not all(shape(row) for row in rows)):
                raise ValueError(f"unit {name} {judge}: {result['rejectionCount']} rejections, "
                                 f"expected {expected[which]} of the recorded shape")
            print(f"{label} unit {name} {judge}: {expected[which]}/{c['cases']} rejected, all of the recorded shape",
                  flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("units", nargs="*", default=list(COMPARISONS))
    names = parser.parse_args().units
    with tempfile.TemporaryDirectory() as name:
        for patched, label, host in judge_hosts(Path(name)):
            check(Path(name) / label, host, label, "patched" if patched else "original", names)


if __name__ == "__main__":
    main()
