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
ORIGINAL_REV = "2e39e70496aa02986ca6a820c5d497e816b69d7e"
SDK = ROOT / "approval/unit5-approval-binding"
INBOX = ROOT / "turns/unit14-queue-claim"


def record_and_check(smh, directory, mode, script, expected_runs, expected_steps, protocol="",
                     previous=None, upstream=UPSTREAM):
    recording = directory / f"{mode}.jsonl"
    with recording.open("w") as out:
        subprocess.run(["node", "--import", upstream / "node_modules/tsx/dist/loader.mjs",
                        script, "--headers" if mode.startswith("headers") else "--record"], cwd=script.parent, input=protocol, stdout=out,
                       env={**os.environ, "TSX_TSCONFIG_PATH": str(upstream / "tsconfig.json")},
                       text=True, check=True)
    check_recording(smh, directory, mode, expected_runs, expected_steps, previous)


def record_system(directory, host=UPSTREAM):
    # The real Web scaffold is resolved relative to a test inside apps/web/tests.
    tests = host / "apps/web/tests"
    with tempfile.NamedTemporaryFile(suffix=".e2e.ts", prefix="shared-system-", dir=tests) as staged:
        shutil.copyfile(ROOT / "test-support/system-stop.e2e.ts", staged.name)
        subprocess.run([host / "node_modules/.bin/vitest", "run", "--config", "vitest.web.config.ts",
                        Path(staged.name).name], cwd=host, check=True, env={**os.environ,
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


def original_host(directory):
    host = directory / "built-host"
    subprocess.run(["git", "clone", "--quiet", "--local", "--no-checkout", UPSTREAM, host], check=True)
    subprocess.run(["git", "checkout", "--quiet", "--detach", ORIGINAL_REV], cwd=host, check=True)
    workspace_bin = UPSTREAM / "node_modules/.bin"
    pnpm = workspace_bin / "pnpm"
    if not os.access(pnpm, os.X_OK):
        raise RuntimeError(f"Install the upstream workspace dependencies first (missing {pnpm})")
    # Lifecycle scripts may invoke pnpm again. Prefer the clean checkout's
    # binaries once installed, including in those nested invocations.
    env = {**os.environ, "PATH": os.pathsep.join(map(str, [
        host / "node_modules/.bin", workspace_bin, os.environ["PATH"]]))}
    subprocess.run([pnpm, "install", "--frozen-lockfile", "--offline"], cwd=host, env=env, check=True)
    subprocess.run([host / "node_modules/.bin/pnpm", "run", "build:artifacts"], cwd=host, env=env, check=True)
    if (subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=host, text=True).strip() != ORIGINAL_REV
            or subprocess.check_output(["git", "status", "--porcelain"], cwd=host)):
        raise ValueError("the original Web Host requires a clean checkout of " + ORIGINAL_REV)
    return host


def host_scenarios(path):
    cases = {}
    for row in map(json.loads, path.read_text().splitlines()):
        # A new Host allocates a new child session. Each notice must first
        # refer to the real child of its own run.
        key = row["input"]["key"]
        for frame in row["output"]["steps"]:
            for notice in frame["notices"]:
                if notice["sender"] != key["sessionId"]:
                    raise ValueError("parent received a notice from the wrong child")
                notice["sender"] = "<child>"
        key["sessionId"] = "<child>"
        cases[json.dumps(row["input"], sort_keys=True)] = row["output"]
    return cases


def observations(path, mode):
    cases = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        # The controller allocates an opaque message ID per run. The
        # per-baseline smh check has already verified the actual ID.
        if mode == "recovery":
            prompt = row["input"]["prompt"]
            for frame in row["output"]["steps"]:
                for item in frame["queued"] + frame["users"]:
                    if item != prompt:
                        raise ValueError("prompt identity changed during recovery")
                    item["messageId"] = "<allocated>"
            prompt["messageId"] = "<allocated>"
        cases[json.dumps(row["input"], sort_keys=True)] = row["output"]
    return cases


def check_original(smh, directory, protocol):
    base = (directory / "original").resolve()
    base.mkdir()
    source = original_host(directory)
    (base / "upstream").symlink_to(source, target_is_directory=True)
    record_system(base, source)
    check_recording(smh, base, "system", 9, 29)
    if host_scenarios(base / "system.jsonl") != host_scenarios(directory / "system.jsonl"):
        raise ValueError("original and patched Web Host stop recordings differ")

    for path in map(Path, [
        "test-support/compare-predictions.mjs", "test-support/record-inbox-recovery.mjs",
        "test-support/record-session-cut.mjs", "turns/unit14-queue-claim/compare-claims.mjs",
        "approval/unit5-approval-binding/package.json", "approval/unit5-approval-binding/probe.ts",
        "ui/unit35-paged-card/compare-windows.mjs",
    ]):
        (base / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, base / path)
    for mode, script, count, steps, stdin in [
        ("inbox", "turns/unit14-queue-claim/compare-claims.mjs", 496, 1568, ""),
        ("approvals", "approval/unit5-approval-binding/probe.ts", 576, 2304, protocol),
    ]:
        record_and_check(smh, base, mode, base / script, count, steps, stdin, upstream=source)
        if (base / f"{mode}.jsonl").read_bytes() != (directory / f"{mode}.jsonl").read_bytes():
            raise ValueError(f"{mode}: original and patched recordings differ")
    for mode, count, steps, script, old, affected in [
        ("headers", 4, 14, "ui/unit35-paged-card/compare-windows.mjs", "headers-original",
         lambda i: "start" not in i["steps"]),
        ("cards", 16, 32, "ui/unit35-paged-card/compare-windows.mjs", "cards-raw",
         lambda i: i["steps"][0]["key"]["callId"] == i["steps"][1]["key"]["callId"]),
        ("session-cut", 8, 56, "test-support/record-session-cut.mjs", "session-cut-original",
         lambda i: "claim" in i["steps"] or "answer" not in i["steps"]),
        ("recovery", 6, 30, "test-support/record-inbox-recovery.mjs", "recovery-original",
         lambda i: "claim" in i["steps"] and "recordUser" not in i["steps"]),
    ]:
        record_and_check(smh, base, old, base / script, count, steps,
                         previous=(mode, affected), upstream=source)
        before = observations(base / f"{old}.jsonl", mode)
        after = observations(directory / f"{mode}.jsonl", mode)
        if before.keys() != after.keys() or any(
                (before[k] != after[k]) != affected(json.loads(k)) for k in before):
            raise ValueError(f"{mode}: original/patched runtime comparison differs from designated cases")
        if mode == "session-cut":
            for key, prior in before.items():
                schedule = json.loads(key)
                for index, (left, right) in enumerate(zip(prior["steps"], after[key]["steps"])):
                    prefix = schedule["steps"][:index + 1]
                    fields = set()
                    if "restart" in prefix:
                        if "answer" not in prefix:
                            fields.add("decisions")
                        if "claim" in prefix:
                            fields.add("stepQueue" if schedule["atStep"] else "turnQueue")
                    if {name for name in left if left[name] != right[name]} != fields:
                        raise ValueError(f"unexpected cold-recovery field difference at {key}, step {index}")
        print(f"{mode}: original vs patched TypeScript differed on exactly "
              f"{sum(before[k] != after[k] for k in before)}/{count} cases", flush=True)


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
        record_and_check(smh, Path(tmp), "session-cut", ROOT / "test-support/record-session-cut.mjs", 8, 56)
        record_and_check(smh, Path(tmp), "headers", ROOT / "ui/unit35-paged-card/compare-windows.mjs", 4, 14,
                         previous=("headers-original", lambda i: "start" not in i["steps"]))
        check_original(smh, Path(tmp), protocol)


if __name__ == "__main__":
    main()
