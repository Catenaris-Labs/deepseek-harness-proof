"""Replay observed SDK approvals, production inbox claims, cold repair, chat cards and Host child stops with the pinned smh."""
import itertools
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT / "upstream"
SDK = ROOT / "approval/unit5-approval-binding"
INBOX = ROOT / "turns/unit14-queue-claim"


def record_and_check(smh, directory, mode, script, expected_runs, expected_steps, protocol="",
                     previous=None):
    recording = directory / f"{mode}.jsonl"
    with recording.open("w") as out:
        subprocess.run(["node", "--import", UPSTREAM / "node_modules/tsx/dist/loader.mjs",
                        script, "--record"], cwd=script.parent, input=protocol, stdout=out,
                       env={**os.environ, "TSX_TSCONFIG_PATH": str(UPSTREAM / "tsconfig.json")},
                       text=True, check=True)
    check_recording(smh, directory, mode, expected_runs, expected_steps, previous)


def record_system(directory):
    # The real Web scaffold is resolved relative to a test inside apps/web/tests.
    tests = UPSTREAM / "apps/web/tests"
    with tempfile.NamedTemporaryFile(suffix=".e2e.ts", prefix="shared-system-", dir=tests) as staged:
        shutil.copyfile(ROOT / "test-support/system-stop.e2e.ts", staged.name)
        subprocess.run([UPSTREAM / "node_modules/.bin/vitest", "run", "--config", "vitest.web.config.ts",
                        Path(staged.name).name], cwd=UPSTREAM, check=True, env={**os.environ,
                        "DSH_SNAPSHOT": "replay", "DSH_SYSTEM_RECORDING": str(directory / "system.jsonl")})


def check_recording(smh, directory, mode, expected_runs, expected_steps, previous=None):
    recording = directory / f"{mode}.jsonl"
    runs = [json.loads(line) for line in recording.read_text().splitlines()]
    if any("error" in run for run in runs):
        raise ValueError(next(run["error"] for run in runs if "error" in run))
    counts = [(len(run["input"]["steps"]), len(run["output"]["steps"])) for run in runs]
    cases = {run.get("name", json.dumps(run["input"], sort_keys=True)) for run in runs}
    steps = sum(a for a, _ in counts)
    if (len(runs) != expected_runs or len(cases) != expected_runs
            or steps != expected_steps or any(a != b for a, b in counts)):
        raise ValueError(f"incomplete {mode} recording")
    print(f"{mode}: {len(runs)} runs, {steps} per-event observations", flush=True)
    binary = str(ROOT / "model/.lake/build/bin/model-replay")
    config = directory / f"{mode}.json"
    subject = {
        "cases": recording.name, "recorded": mode,
        "semantics": shlex.join([binary, mode]),
        "observe": ["steps"],
    }
    config.write_text(json.dumps(subject))
    report = directory / f"{mode}-report.json"
    subprocess.run([smh, "check", config, "--report", report], check=True)
    if previous:
        variant, distinguishes = previous
        subject["semantics"] = shlex.join([binary, variant])
        config.write_text(json.dumps(subject))
        expected = {i for i, run in enumerate(runs) if distinguishes(run["input"])}
        result = subprocess.run([smh, "check", config, "--report", report], text=True, capture_output=True)
        if result.returncode != 1:
            raise ValueError(f"{variant}: expected a semantic difference: {result.stdout}{result.stderr}")
        row = json.loads(report.read_text())["results"][mode]
        if not expected or row["mismatchCount"] != len(expected) or {m["id"] for m in row["mismatches"]} != expected:
            raise ValueError(f"{variant}: unexpected set of differing traces")
        print(f"{variant}: differed on exactly {len(expected)}/{len(runs)} designated traces", flush=True)


def main():
    fields = json.loads((SDK / "domain.json").read_text())["fields"]
    inputs = [dict(zip(fields, row)) for row in itertools.product(*(f["enum"] for f in fields.values()))]
    protocol = "".join(json.dumps({"id": n, "input": case}) + "\n" for n, case in enumerate(inputs))
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    with tempfile.TemporaryDirectory(prefix="smh-recorded-") as tmp:
        record_system(Path(tmp))
        check_recording(smh, Path(tmp), "system", 9, 29)
        record_and_check(smh, Path(tmp), "approvals", SDK / "probe.ts", len(inputs), 4 * len(inputs), protocol)
        record_and_check(smh, Path(tmp), "cards", ROOT / "ui/unit35-paged-card/compare-windows.mjs", 16, 32,
                         previous=("cards-raw", lambda i: i["steps"][0]["key"]["callId"] == i["steps"][1]["key"]["callId"]))
        record_and_check(smh, Path(tmp), "recovery", ROOT / "test-support/record-inbox-recovery.mjs", 6, 30,
                         previous=("recovery-original", lambda i: "claim" in i["steps"] and "recordUser" not in i["steps"]))
        # Zero to three messages in each queue; all boundary schedules of length 0–4.
        record_and_check(smh, Path(tmp), "inbox", INBOX / "compare-claims.mjs", 4 * 4 * 31, 4 * 4 * sum(n * 2**n for n in range(5)))


if __name__ == "__main__":
    main()
