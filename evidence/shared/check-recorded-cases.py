"""Replay observed SDK approvals, production inbox claims, cold repair, chat cards and Host child stops with the pinned smh."""
import fcntl
import itertools
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

from runtime_certificates import certify_baseline
from host_baseline import UPSTREAM, check_checkout, pinned_revision

ROOT = Path(__file__).resolve().parents[2]
SDK = ROOT / "evidence/approval/unit5-approval-binding"
INBOX = ROOT / "evidence/turns/unit14-queue-claim"
CRASH_LOGS = "crash-prefix-logs.ndjson"


def record_and_check(smh, directory, mode, script, expected_runs, expected_steps, protocol="",
                     previous=None, upstream=UPSTREAM):
    recording = directory / f"{mode}.jsonl"
    with recording.open("w") as out:
        subprocess.run(["node", "--import", upstream / "node_modules/tsx/dist/loader.mjs",
                        script, "--headers" if mode.startswith("headers") else "--record"], cwd=script.parent, input=protocol, stdout=out,
                       env={**os.environ, "TSX_TSCONFIG_PATH": str(upstream / "tsconfig.json")},
                       text=True, check=True)
    check_recording(smh, directory, mode, expected_runs, expected_steps, previous)


def record_system(directory, host):
    # The real Web scaffold is resolved relative to a test inside apps/web/tests.
    tests = host / "apps/web/tests"
    with tempfile.NamedTemporaryFile(suffix=".e2e.ts", prefix="shared-system-", dir=tests) as staged:
        shutil.copyfile(ROOT / "evidence/shared/system-stop.e2e.ts", staged.name)
        subprocess.run([host / "node_modules/.bin/vitest", "run", "--config", "vitest.web.config.ts",
                        Path(staged.name).name], cwd=host, check=True, env={**os.environ,
                        "DSH_SNAPSHOT": "replay", "DSH_JOB_RECORDING": str(directory / "detached-job.jsonl"),
                        "DSH_SYSTEM_RECORDING": str(directory / "system.jsonl"),
                        "DSH_SESSION_DUMP": str(host / CRASH_LOGS)})


AWAIT_CASES = 60


def record_await(directory, host, patched):
    """Pause the claim window and prompt admission at each real await point, complete
    other Host requests meanwhile, and replay every schedule in Lean."""
    baseline = "patched" if patched else "original"
    recording = directory / "await.jsonl"
    recording.unlink(missing_ok=True)
    tests = host / "apps/web/tests"
    with tempfile.NamedTemporaryFile(suffix=".e2e.ts", prefix="shared-await-", dir=tests) as staged:
        shutil.copyfile(ROOT / "evidence/shared/await-interleavings.e2e.ts", staged.name)
        subprocess.run([host / "node_modules/.bin/vitest", "run", "--config", "vitest.web.config.ts",
                        Path(staged.name).name], cwd=host, check=True, env={**os.environ,
                        "DSH_SNAPSHOT": "replay", "DSH_AWAIT_RECORDING": str(recording),
                        "DSH_SESSION_DUMP": str(host / CRASH_LOGS)})
    rows = [json.loads(line) for line in recording.read_text().splitlines()]
    if len(rows) != AWAIT_CASES or len({json.dumps(r["input"]) for r in rows}) != AWAIT_CASES:
        raise ValueError(f"await {baseline}: expected {AWAIT_CASES} distinct schedules, got {len(rows)}")
    replay = subprocess.run([ROOT / "lean/model/.lake/build/bin/model-replay", "await" if patched else "await-original"],
                            input="".join(json.dumps({"id": i, "input": r["input"]}) + "\n" for i, r in enumerate(rows)),
                            text=True, capture_output=True, check=True)
    predictions = [json.loads(line) for line in replay.stdout.splitlines()]
    if len(predictions) != len(rows):
        raise ValueError(f"await {baseline}: Lean returned {len(predictions)} predictions for {len(rows)} inputs")
    for i, (row, prediction) in enumerate(zip(rows, predictions)):
        if prediction != {"id": i, "output": row["output"]}:
            raise ValueError(f"await {baseline} {row['input']}: Host {row['output']}, Lean {prediction}")
    stopped = [r for r in rows if window_stop(r["input"])]
    if len(stopped) != 25:
        raise ValueError(f"await {baseline}: expected 25 in-window stop schedules")
    for row in stopped:
        obs = row["output"]
        copies = sum(obs[key].count("AWAIT_TARGET") for key in ("users", "nextTurn", "nextStep"))
        if copies != int(patched) or obs["requeued"]:
            raise ValueError(f"await {baseline}: unexpected cancellation/retry result: {row}")
    print(f"await {baseline}: all {len(rows)} paused schedules matched Lean "
          f"({len(stopped)} in-window stops)", flush=True)
    if not patched:
        print("KNOWN ISSUE: cancellation between claim and user/message loses accepted message", flush=True)
    return rows


def window_stop(schedule):
    return schedule["point"] != "admission" and "stop" in schedule["ops"]


def check_job_crash(host, baseline):
    if baseline == "patched":
        subprocess.run([host / "node_modules/.bin/vitest", "run", "packages/jobs/jobs-local/tests/jobs.spec.ts"],
                       cwd=host, check=True)
        print("jobs-local patched: same-process resume preserved the live job until its sole producer settlement",
              flush=True)
    subprocess.run(["sh", ROOT / "evidence/recovery/unit38-job-host-crash/run.sh"], check=True,
                   env={**os.environ, "DSH_UNIT38_UPSTREAM": str(host), "DSH_JOB_AUDIT_BASELINE": baseline})


def sweep_crash_prefixes(host, patched):
    """Cold-open every record prefix of the dumped Host logs with this baseline's repair."""
    with tempfile.TemporaryDirectory(dir=host / "apps/web/tests", prefix="crash-prefix-") as staging:
        script = Path(staging) / "crash-prefix-sweep.ts"
        shutil.copyfile(ROOT / "evidence/shared/crash-prefix-sweep.ts", script)
        run = subprocess.run(["node", "--import", host / "node_modules/tsx/dist/loader.mjs", script,
                              "patched" if patched else "original", host / CRASH_LOGS],
                             cwd=host, env={**os.environ, "TSX_TSCONFIG_PATH": str(host / "tsconfig.json")},
                             text=True, stdout=subprocess.PIPE, check=True)
    summary = json.loads(run.stdout)
    print(f"crash prefixes {summary['baseline']}: {summary['logs']} logs from {summary['scenarios']} scenarios, "
          f"{summary['prefixes']} prefixes, {summary['opens']} cold opens; violations {json.dumps(summary['violations'])}",
          flush=True)
    counts = summary["violations"]
    print(f"crash prefixes {summary['baseline']}: steer-split={counts.get('steer-split', 0)}, "
          f"job-unsettled={counts.get('job-unsettled', 0)}", flush=True)


def compare_steer_observations(rows, scans, patched):
    baseline = "patched" if patched else "original"
    expected = [("jsonl", cut, None) for cut in ("A", "B", "C")]
    expected += [(cut, cut, None) for cut in ("claim", "sqlite-before", "sqlite-middle", "sqlite-commit")]
    if sorted(s["mode"] for s in scans) != ["zstd-48k", "zstd-56k", "zstd-small"]:
        raise ValueError("missing compressed fixture")
    for scan in scans:
        mode = scan["mode"]
        spans = scan["ranges"]
        if ([n for span in spans for n in range(span["first"], span["last"] + 1)]
                != list(range(scan["bytes"] + 1))):
            raise ValueError("missing compressed byte boundary")
        removal_count = (2 if mode == "zstd-small" else 4) - 1
        middle = [n for span in spans if not patched and span["count"] == removal_count
                  for n in range(span["first"], span["last"] + 1)]
        if bool(scan["middlePlainBytes"]) != bool(middle):
            raise ValueError("decoded inbox disagrees with expected move boundary")
        expected.extend((mode, "B", n) for n in middle)
        expected.append((mode, "C", scan["bytes"]))
        print(f"steer {baseline}: {len(middle)} B cold opens; {json.dumps(scan)}", flush=True)

    if (sorted((r["mode"], r["cut"], r.get("end")) for r in rows) != sorted(expected)
            or any(r["baseline"] != baseline for r in rows)):
        raise ValueError("incomplete cold-delivery observations")
    cuts = {"A": "before", "B": "removed", "C": "inserted", "claim": "claim",
            "sqlite-before": "before", "sqlite-middle": "before", "sqlite-commit": "inserted"}
    inputs = [{"id": i, "input": {"prompt": {"messageId": r["messageId"], "requestId": r["requestId"]},
                                  "cut": cuts[r["cut"]]}} for i, r in enumerate(rows)]
    replay = subprocess.run([ROOT / "lean/model/.lake/build/bin/model-replay", "steer" if patched else "steer-original"],
                            input="".join(json.dumps(v) + "\n" for v in inputs),
                            text=True, capture_output=True, check=True)
    fields = ("nextTurn", "nextStep", "users", "retry", "requeued", "modelRequests")
    observed = [{"id": i, "output": {k: row[k] for k in fields}} for i, row in enumerate(rows)]
    if [json.loads(line) for line in replay.stdout.splitlines()] != observed:
        raise ValueError(f"{baseline} Lean and cold Host delivery observations disagree")
    print(f"steer {baseline}: all {len(rows)} real cold opens matched Lean", flush=True)
    if not patched:
        print("KNOWN ISSUE: steer split across torn batch loses accepted message", flush=True)


def check_subagent_interrupt(host, baseline):
    suites = ["packages/subagent/subagent/tests/continuation.spec.ts",
              "packages/subagent/subagent/tests/sibling-messages.spec.ts"]
    subprocess.run([host / "node_modules/.bin/vitest", "run", *suites], cwd=host, check=True)
    print(f"subagent {baseline}: continuation and sibling messaging suites passed", flush=True)


def check_claim_crash(host, suite="claim-crash.e2e.ts", durable=False):
    unit = ROOT / "evidence/turns/unit17-stop-boundary"
    with tempfile.TemporaryDirectory(dir=host / "apps/web/tests", prefix="claim-crash-") as staging:
        stage = Path(staging)
        for src in [unit / suite, unit / "claim-crash-harness.ts", unit / "claim-crash-probe.mjs",
                    ROOT / "evidence/shared/web-host.ts", ROOT / "evidence/recovery/unit21-host-crash-recovery/crash-barrier.mjs"]:
            shutil.copyfile(src, stage / src.name)
        subprocess.run([host / "node_modules/.bin/vitest", "run", "--config", "vitest.web.config.ts",
                        f"{stage.name}/{Path(suite).name}"], cwd=host, check=True,
                       env={**os.environ, "DSH_SNAPSHOT": "replay", "DSH_DURABLE_DISCARD": str(int(durable))})


def record_steer_recovery(host, patched):
    with tempfile.TemporaryDirectory(dir=host / "apps/web/tests", prefix="steer-recovery-") as staging:
        stage = Path(staging)
        for src in [ROOT / "evidence/shared/web-host.ts", ROOT / "evidence/recovery/unit21-host-crash-recovery/crash-barrier.mjs",
                    *sorted((ROOT / "evidence/shared/steer-recovery").glob("*"))]:
            shutil.copyfile(src, stage / src.name)
        report = stage / "observations.ndjson"
        subprocess.run([host / "node_modules/.bin/vitest", "run", "--config", "vitest.web.config.ts",
                        f"{stage.name}/steer-recovery.e2e.ts"], cwd=host, check=True,
                       env={**os.environ, "DSH_SNAPSHOT": "replay", "DSH_TEST_PATCHED": str(int(patched)),
                            "DSH_SESSION_DUMP": str(host / CRASH_LOGS),
                            "DSH_STEER_REPORT": str(report), "DSH_ZSTD_REPORT": str(stage / "scans.ndjson")})
        rows = [json.loads(line) for line in report.read_text().splitlines()]
        scans = [json.loads(line) for line in (stage / "scans.ndjson").read_text().splitlines()]
        compare_steer_observations(rows, scans, patched)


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
    binary = str(ROOT / "lean/model/.lake/build/bin/model-replay")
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


def host_cache():
    """Directory for built Host checkouts keyed by revision, or None when HOST_CACHE=off."""
    value = os.environ.get("HOST_CACHE")
    if value == "off":
        return None
    if value:
        return Path(value)
    return Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "deepseek-harness-proof/hosts"


# Locks stay held until this process exits, so concurrent checks never reset or prune a Host in use.
HELD_LOCKS = []


def lock(path, blocking=True):
    handle = open(path, "a")
    try:
        fcntl.flock(handle, fcntl.LOCK_EX | (0 if blocking else fcntl.LOCK_NB))
    except BlockingIOError:
        handle.close()
        return None
    HELD_LOCKS.append(handle)
    return handle


def install_and_build(host, revision):
    subprocess.run(["git", "clone", "--quiet", "--local", "--no-checkout", UPSTREAM, host], check=True)
    subprocess.run(["git", "checkout", "--quiet", "--detach", revision], cwd=host, check=True)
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


def build_key(revision):
    node = subprocess.check_output(["node", "--version"], text=True).strip()
    return f"revision {revision}\nnode {node}\n"


def build_host(directory, patched):
    """A clean, built checkout of the pinned revision. Cached builds are reused only when
    their recorded revision and Node version match and the checkout resets to a clean tree."""
    revision = pinned_revision(patched)
    cache = host_cache()
    if cache is None:
        host = directory / ("patched-host" if patched else "built-host")
        install_and_build(host, revision)
        check_checkout(host, revision)
        return host
    cache.mkdir(parents=True, exist_ok=True)
    lock(cache / f"{revision}.lock")
    host, stamp = cache / revision, cache / f"{revision}.stamp"
    key = build_key(revision)
    if stamp.exists() and stamp.read_text() == key and host.is_dir():
        # Undo anything a test left behind; build outputs and dependencies are ignored files and stay.
        subprocess.run(["git", "checkout", "--quiet", "--detach", "--force", revision], cwd=host, check=True)
        subprocess.run(["git", "clean", "-fdq"], cwd=host, check=True)
        check_checkout(host, revision)
        print(f"build: reused cached Host {revision[:12]} from {cache}", flush=True)
        return host
    stamp.unlink(missing_ok=True)
    shutil.rmtree(host, ignore_errors=True)
    install_and_build(host, revision)
    check_checkout(host, revision)
    stamp.write_text(key)
    return host


def prune_host_cache(keep):
    """Remove cached Hosts for other revisions unless another check holds them."""
    cache = host_cache()
    if cache is None or not cache.is_dir():
        return
    for stamp in cache.glob("*.stamp"):
        revision = stamp.name[:-len(".stamp")]
        if revision in keep or lock(cache / f"{revision}.lock", blocking=False) is None:
            continue
        stamp.unlink()
        shutil.rmtree(cache / revision, ignore_errors=True)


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


def reuses_card_id(schedule):
    ids = [step["key"]["callId"] for step in schedule["steps"]]
    return len(ids) != len(set(ids))


ORIGINAL_COPIES = [
    "evidence/shared/compare-predictions.mjs", "evidence/shared/record-inbox-recovery.mjs",
    "evidence/shared/record-session-cut.mjs", "evidence/turns/unit14-queue-claim/compare-claims.mjs",
    "evidence/approval/unit5-approval-binding/package.json", "evidence/approval/unit5-approval-binding/probe.ts",
    "evidence/ui/unit35-paged-card/compare-windows.mjs",
]
EQUAL_MODES = [
    ("inbox", "evidence/turns/unit14-queue-claim/compare-claims.mjs", 496, 1568),
    ("approvals", "evidence/approval/unit5-approval-binding/probe.ts", 576, 2304),
]
DESIGNATED_MODES = [
    ("headers", 4, 14, "evidence/ui/unit35-paged-card/compare-windows.mjs", "headers-original",
     lambda i: "start" not in i["steps"]),
    ("cards", 176, 512, "evidence/ui/unit35-paged-card/compare-windows.mjs", "cards-raw",
     reuses_card_id),
    ("session-cut", 1416, 10704, "evidence/shared/record-session-cut.mjs", "session-cut-original",
     lambda i: ("claim" in i["steps"] and "recordUser" not in i["steps"]) or ("ask" in i["steps"] and "answer" not in i["steps"])),
    ("recovery", 180, 1422, "evidence/shared/record-inbox-recovery.mjs", "recovery-original",
     lambda i: "claim" in i["steps"] and "recordUser" not in i["steps"]),
]


def record_original(smh, base, protocol):
    """Every original-baseline recording and its own model checks. Reads nothing the patched run writes."""
    base.mkdir()
    source = build_host(base.parent, False)
    (base / "upstream").symlink_to(source, target_is_directory=True)
    check_subagent_interrupt(source, "original")
    check_job_crash(source, "original")
    record_steer_recovery(source, False)
    record_system(base, source)
    record_await(base, source, False)
    sweep_crash_prefixes(source, False)
    check_recording(smh, base, "detached-job", 1, 6)
    check_recording(smh, base, "system", 60, 255)
    for path in map(Path, ORIGINAL_COPIES):
        (base / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, base / path)
    for mode, script, count, steps in EQUAL_MODES:
        record_and_check(smh, base, mode, base / script, count, steps, protocol if mode == "approvals" else "",
                         upstream=source)
    for mode, count, steps, script, old, affected in DESIGNATED_MODES:
        record_and_check(smh, base, old, base / script, count, steps,
                         previous=(mode, affected), upstream=source)
    certify_baseline(source, base, False)


def compare_baselines(base, directory):
    """Original against patched recordings: equal where no fix applies, different exactly where one does."""
    original = observations(base / "await.jsonl", "await")
    new = observations(directory / "await.jsonl", "await")
    designated = {k for k in original if window_stop(json.loads(k))}
    if original.keys() != new.keys() or {k for k in original if original[k] != new[k]} != designated:
        raise ValueError("await: baseline differences did not match the designated in-window stops")
    print(f"await: original vs patched Host differed on exactly {len(designated)}/{len(original)} schedules", flush=True)
    if observations(base / "detached-job.jsonl", "detached-job") != observations(directory / "detached-job.jsonl", "detached-job"):
        raise ValueError("published job lifetime changed across builds")
    print("detached-job: original and patched Host observations agree at all six boundaries", flush=True)
    if host_scenarios(base / "system.jsonl") != host_scenarios(directory / "system.jsonl"):
        raise ValueError("original and patched Web Host stop recordings differ")
    for mode, *_ in EQUAL_MODES:
        if (base / f"{mode}.jsonl").read_bytes() != (directory / f"{mode}.jsonl").read_bytes():
            raise ValueError(f"{mode}: original and patched recordings differ")
    for mode, count, steps, script, old, affected in DESIGNATED_MODES:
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
                        if "ask" in prefix and "answer" not in prefix:
                            fields.add("decisions")
                        if "claim" in prefix and "recordUser" not in prefix:
                            fields.add("stepQueue" if schedule["atStep"] else "turnQueue")
                    if {name for name in left if left[name] != right[name]} != fields:
                        raise ValueError(f"unexpected cold-recovery field difference at {key}, step {index}")
        print(f"{mode}: original vs patched TypeScript differed on exactly "
              f"{sum(before[k] != after[k] for k in before)}/{count} cases", flush=True)


def setup():
    fields = json.loads((SDK / "domain.json").read_text())["fields"]
    inputs = [dict(zip(fields, row)) for row in itertools.product(*(f["enum"] for f in fields.values()))]
    protocol = "".join(json.dumps({"id": n, "input": case}) + "\n" for n, case in enumerate(inputs))
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    return inputs, protocol, smh


def record_patched(smh, tmp, inputs, protocol):
    patched = build_host(tmp, True)
    check_subagent_interrupt(patched, "patched")
    subprocess.run([patched / "node_modules/.bin/vitest", "run",
                    "packages/core/agent-loop/tests/inbox.spec.ts",
                    "packages/api/session-controller/tests/session-pending-submissions.client.spec.ts",
                    "packages/client/ui-chat/tests/conversation-node-definitions.client.spec.ts"],
                   cwd=patched, check=True)
    print("queue move: Host projection, cold repair, submission receipts and Chat history passed", flush=True)
    check_job_crash(patched, "patched")
    check_claim_crash(patched)
    print("claim crash: only the missing lane was restored across two cold opens", flush=True)
    record_steer_recovery(patched, True)
    record_system(tmp, patched)
    record_await(tmp, patched, True)
    sweep_crash_prefixes(patched, True)
    check_recording(smh, tmp, "detached-job", 1, 6)
    check_recording(smh, tmp, "system", 60, 255)
    record_and_check(smh, tmp, "approvals", SDK / "probe.ts", len(inputs), 4 * len(inputs), protocol)
    record_and_check(smh, tmp, "cards", ROOT / "evidence/ui/unit35-paged-card/compare-windows.mjs", 176, 512,
                     previous=("cards-raw", reuses_card_id))
    record_and_check(smh, tmp, "recovery", ROOT / "evidence/shared/record-inbox-recovery.mjs", 180, 1422,
                     previous=("recovery-original", lambda i: "claim" in i["steps"] and "recordUser" not in i["steps"]))
    # Zero to three messages in each queue; all boundary schedules of length 0–4.
    record_and_check(smh, tmp, "inbox", INBOX / "compare-claims.mjs", 4 * 4 * 31, 4 * 4 * sum(n * 2**n for n in range(5)))
    record_and_check(smh, tmp, "session-cut", ROOT / "evidence/shared/record-session-cut.mjs", 1416, 10704)
    record_and_check(smh, tmp, "headers", ROOT / "evidence/ui/unit35-paged-card/compare-windows.mjs", 4, 14,
                     previous=("headers-original", lambda i: "start" not in i["steps"]))
    certify_baseline(patched, tmp, True)


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--original-into":
        # Child process: the original baseline, recorded into the parent's directory.
        _, protocol, smh = setup()
        record_original(smh, Path(sys.argv[2]), protocol)
        return
    inputs, protocol, smh = setup()
    prune_host_cache({pinned_revision(False), pinned_revision(True)})
    with tempfile.TemporaryDirectory(prefix="smh-recorded-") as name:
        tmp = Path(name).resolve()
        base = tmp / "original"
        # The two baselines share no Host, directory or port, so the original records concurrently.
        log = (tmp / "original.log").open("w")
        child = subprocess.Popen([sys.executable, __file__, "--original-into", base],
                                 stdout=log, stderr=subprocess.STDOUT)
        def finish_original(stop):
            if stop:
                child.kill()
            status = child.wait()
            log.close()
            print("== original baseline", flush=True)
            print((tmp / "original.log").read_text(), end="", flush=True)
            return status
        print("== patched baseline", flush=True)
        try:
            record_patched(smh, tmp, inputs, protocol)
        except BaseException:
            finish_original(stop=True)
            raise
        status = finish_original(stop=False)
        if status != 0:
            raise SystemExit(f"original baseline recording failed with status {status}")
        print("== original against patched", flush=True)
        compare_baselines(base, tmp)


if __name__ == "__main__":
    main()
