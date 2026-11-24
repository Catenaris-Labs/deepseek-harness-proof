"""Certify complete finite deployments using actual probe output as Lean data."""
import argparse
import os
import itertools
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LAKE = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")


def ctor(value):
    if type(value) is bool:
        return str(value).lower()
    if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9]*", value):
        raise ValueError(value)
    return "." + value


def string(value):
    if type(value) is not str or not value.isascii() or (value and not value.isprintable()):
        raise ValueError(value)
    return json.dumps(value)


def count(n):
    if type(n) is not int or n < 0:
        raise ValueError(n)
    return str(n)


def seq(xs, f):
    return "[" + ", ".join(map(f, xs)) + "]"


def record(*xs):
    return "⟨" + ", ".join(xs) + "⟩"


def workspace(row):
    p = row["policy"]
    policy = record(record(string(p["sessionId"])), ctor(p["workspace"]), seq(p["extra"], ctor), string(p["mode"]))
    writes = seq(row["writes"], lambda w: record(ctor(w["root"]), string(w["code"]), string(w["contents"])))
    return record(policy, writes)


def network(row):
    return record(string(row["code"]), seq(row["spawns"], string), count(row["connections"]), count(row["requests"]))


def proof_source(unit, data):
    prefix = "Workspace" if unit == 7 else "Network"
    source = [f"import Unit{unit}", f"open Unit{unit}", "namespace RecordedDeployment",
              "set_option maxHeartbeats 5000000", "set_option maxRecDepth 4096"]
    # Intern identical observed values to keep both the terms and kernel reduction small.
    defs = {}
    rows = []
    for case, observed in data:
        if unit == 7:
            literal = record(seq(observed["steps"], lambda xs: seq(xs, workspace)), seq(observed["retained"], workspace))
        else:
            literal = record(network(observed["first"]), network(observed["second"]))
        if literal not in defs:
            name = "observation" + str(len(defs))
            defs[literal] = name
            source.append(f"private def {name} : {prefix}Output := {literal}")
        rows.append("  | " + record(*map(ctor, case.values())) + " => " + defs[literal])
    keys = list(data[0][0])
    source.extend([f"def measured : {prefix}Input → {prefix}Output", *rows,
                   f"theorem agrees (i : {prefix}Input) : measured i = semantics i := by",
                   "  obtain " + record(*keys) + " := i",
                   "  " + " <;> ".join(["cases " + k for k in keys] + ["rfl"]),
                   "end RecordedDeployment"])
    return "\n".join(source) + "\n"


def certify(unit):
    directory, = ROOT.glob(f"isolation/unit{unit}-*")
    fields = json.loads((directory / "domain.json").read_text())["fields"]
    axes = [v["enum"] if "enum" in v else [False, True] for v in fields.values()]
    cases = [dict(zip(fields, xs)) for xs in itertools.product(*axes)]
    wire = "".join(json.dumps(dict(id=j, input=x)) + "\n" for j, x in enumerate(cases))
    # The subject receives no model predictions. All artefacts live in memory.
    probe = [ROOT / "upstream/node_modules/.bin/tsx", "--tsconfig", ROOT / "upstream/tsconfig.json", "probe.ts"]
    run = subprocess.run(probe, cwd=directory, input=wire, text=True, stdout=subprocess.PIPE, check=True)
    rows = [json.loads(line) for line in run.stdout.splitlines()]
    if [r["id"] for r in rows] != list(range(len(cases))):
        raise ValueError(f"unit {unit}: missing or reordered probe inputs")
    data = [(case, row["output"]) for case, row in zip(cases, rows)]
    subprocess.run([LAKE, "env", "lean", "--stdin"], cwd=directory / "lean", input=proof_source(unit, data),
                   text=True, check=True)
    if unit == 8:
        # These are controls on the certificate checker using the same captured data.
        wrong = [(case, dict(out)) for case, out in data]
        case, out = wrong[0]
        out["first"] = dict(out["first"], connections=out["first"]["connections"] + 1)
        for label, altered, diagnostic in [
                ("missing configuration", data[1:], "Missing cases"),
                ("changed connection count", wrong, "rfl` failed")]:
            failed = subprocess.run([LAKE, "env", "lean", "--stdin"], cwd=directory / "lean",
                                    input=proof_source(unit, altered), capture_output=True, text=True)
            if failed.returncode != 1 or diagnostic.lower() not in failed.stdout.lower():
                raise AssertionError((label, failed.stdout, failed.stderr))
            print(f"Unit 8: kernel certificate rejected {label}", flush=True)
    print(f"Unit {unit}: Lean checked a total observation function from {len(data)} real inputs", flush=True)


def seatbelt_certificate(platform, skip_report=None):
    if platform == "darwin":
        certify(8)
        return
    message = f"SKIPPED Unit 8 Seatbelt kernel certificate (requires macOS, running on {platform})"
    print(message, file=sys.stderr, flush=True)
    if skip_report is not None:
        with skip_report.open("a") as out:
            print(message, file=out)
    if os.environ.get("REQUIRE_ALL_CERTIFICATES") == "1":
        raise SystemExit("REQUIRE_ALL_CERTIFICATES=1 requires the Seatbelt certificate")


if __name__ == "__main__":
    from gate_certificate import certify_gate
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-report", type=Path)
    args = parser.parse_args()
    certify_gate(LAKE)
    certify(7)
    seatbelt_certificate(sys.platform, args.skip_report)
