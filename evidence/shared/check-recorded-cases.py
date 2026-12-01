"""Replay observed SDK approvals, production inbox claims, cold repair, chat cards and Host child stops with the pinned smh."""
import fcntl
import itertools
import hashlib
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
# The control Host is the pinned fix baseline with the durable discard patch applied in reverse.
WITHOUT_DISCARD = ROOT / "evidence/turns/unit17-stop-boundary/optional-discard/without-discard.diff"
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
    env = {**os.environ, "DSH_UNIT38_UPSTREAM": str(host), "DSH_JOB_AUDIT_BASELINE": baseline}
    if baseline == "patched":
        subprocess.run(["sh", ROOT / "evidence/recovery/unit38-job-host-crash/run.sh"], check=True, env=env)
        return
    # The original leaves a running job unsettled (issue 9), so it is recorded, not compared;
    # check-component-judges compares and judges both versions' recordings.
    with tempfile.TemporaryDirectory() as scratch:
        recording = Path(scratch) / "job-crash.jsonl"
        subprocess.run(["sh", ROOT / "evidence/recovery/unit38-job-host-crash/run.sh"], check=True,
                       env={**env, "SMH_MODE": "record", "SMH_FLAG": "--observe", "SMH_RECORD": str(recording)})
        rows = [json.loads(line) for line in recording.read_text().splitlines()]
        if len(rows) != 4 or any("output" not in row for row in rows):
            raise ValueError(f"unit 38 original: expected four recorded observations, got {rows}")
    print("unit 38 original: four job-crash observations recorded", flush=True)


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
    if "jobAudit" in summary:
        audit = summary["jobAudit"]
        if audit["mismatches"]:
            raise ValueError(f"job audit projection differs from the history scan on {audit['mismatches']} repairs")
        print(f"job audit: projection equals the history scan on {audit['compared']} repairs "
              f"({audit['nonempty']} with pending settlements)", flush=True)


# What the cold-repair fixes add when a fixed Host opens a log written by the original Host.
REPAIR_FIXES = {"claim-split": "#2", "approval-open": "#6", "job-unsettled": "#9"}


def repair_fix(event):
    if event["type"] == "agent/inbox/spliced" and "outcome" not in event["data"]:
        return "claim-split"
    if event["type"] == "approval/decided":
        return "approval-open"
    if event["type"] == "job/settled":
        return "job-unsettled"
    return None


def emit_repairs(host, patched, dump, out):
    with tempfile.TemporaryDirectory(dir=host / "apps/web/tests", prefix="crash-prefix-") as staging:
        script = Path(staging) / "crash-prefix-sweep.ts"
        shutil.copyfile(ROOT / "evidence/shared/crash-prefix-sweep.ts", script)
        subprocess.run(["node", "--import", host / "node_modules/tsx/dist/loader.mjs", script,
                        "patched" if patched else "original", dump, "--emit", out],
                       cwd=host, env={**os.environ, "TSX_TSCONFIG_PATH": str(host / "tsconfig.json")}, check=True)
    return [json.loads(line) for line in out.read_text().splitlines()]


def unrecorded_claims(prefix):
    """Message IDs a claim removed from a queue and the prefix neither recorded nor queued again."""
    claimed = set()
    for event in prefix:
        data = event["data"]
        if event["type"] == "agent/inbox/spliced":
            if "outcome" not in data and not data["inserted"] and data.get("removedCount"):
                claimed |= set(event.get("removedIds", ()))
            claimed -= {m["id"] for m in data["inserted"]}
        elif event["type"] == "user/message":
            claimed.discard(data["id"])
    return claimed


def queue_claims(events):
    """Annotate each claim splice with the message IDs it removed, replaying both queues."""
    lanes = {"next-turn": [], "next-step": []}
    out = []
    for event in events:
        if event["type"] == "agent/inbox/spliced":
            data = event["data"]
            lane = lanes[data["target"]]
            start, count = data["start"], data.get("removedCount", 0)
            removed = lane[start:start + count]
            lane[start:start + count] = data["inserted"]
            event = {**event, "removedIds": [m["id"] for m in removed]}
        out.append(event)
    return out


def compare_cold_repairs(original_host, patched_host, directory):
    """Open every prefix of the original Host's logs with both baselines' cold repair. The fixed repair must
    equal the original one apart from the events the repair fixes own; each added event must be justified by
    the prefix itself; and every violation kind outside those fixes must be unchanged."""
    dump = original_host / CRASH_LOGS
    logs = {row["source"]: queue_claims(row["events"])
            for row in map(json.loads, dump.read_text().splitlines())}
    before = emit_repairs(original_host, False, dump, directory / "repairs-original.ndjson")
    after = emit_repairs(patched_host, True, dump, directory / "repairs-patched.ndjson")
    if [(r["source"], r["k"]) for r in before] != [(r["source"], r["k"]) for r in after]:
        raise ValueError("cold repair: the two baselines read different prefixes")
    changed = {kind: 0 for kind in REPAIR_FIXES}
    other_inputs = 0
    for old, new in zip(before, after):
        where = f"{old['source']}@{old['k']}"
        prefix = logs[old["source"]][:old["k"]]
        kept = [e for e in new["closers"] if repair_fix(e) is None]
        if kept != old["closers"]:
            raise ValueError(f"cold repair {where}: the fixed repair changed events no fix owns")
        added = {repair_fix(e) for e in new["closers"]} - {None}
        # The fixes cover every violation they own.
        if set(old["kinds"]) & set(REPAIR_FIXES) - added:
            raise ValueError(f"cold repair {where}: violations {old['kinds']} left unrepaired")
        restored = [m for e in new["closers"] if repair_fix(e) == "claim-split" for m in e["data"]["inserted"]]
        # Restores return only claimed, unrecorded input; an accepted prompt only where it was lost.
        if not {m["id"] for m in restored} <= unrecorded_claims(prefix):
            raise ValueError(f"cold repair {where}: restored input that was not an unrecorded claim")
        users = [m for m in restored if m["source"].get("kind") in ("user", "retry") and "rpcId" in m["source"]]
        if bool(users) != ("claim-split" in old["kinds"]):
            raise ValueError(f"cold repair {where}: restored accepted prompts {len(users)} for violations {old['kinds']}")
        other_inputs += len(restored) - len(users)
        if "approval-open" in added and "approval-open" not in old["kinds"]:
            raise ValueError(f"cold repair {where}: closed an approval that was not pending")
        if "job-unsettled" in added and "job-unsettled" not in old["kinds"]:
            raise ValueError(f"cold repair {where}: settled a job that was not unsettled")
        if set(new["kinds"]) != set(old["kinds"]) - set(REPAIR_FIXES):
            raise ValueError(f"cold repair {where}: violations {old['kinds']} became {new['kinds']}")
        for kind in added:
            changed[kind] += 1
    total = sum(1 for old, new in zip(before, after) if old["closers"] != new["closers"])
    print(f"cold repair across baselines: {len(before)} prefixes of {len(logs)} original Host logs; "
          f"the fixed repair changed {total}, all owned by a fix ("
          + ", ".join(f"{REPAIR_FIXES[k]} {k} {n}" for k, n in changed.items())
          + f"; {other_inputs} restored non-prompt inputs were unrecorded claims); "
          "every other violation kind is unchanged", flush=True)


def steer_outcomes(rows):
    """Cold-start outcome per cut, with the probe's fresh message IDs replaced by their role.
    Compressed frames differ in size between runs, so their cuts are keyed by kind, not byte offset."""
    def role(row, ids):
        return ["TARGET" if i == row["messageId"] else "OTHER" for i in ids]
    out = {}
    for row in rows:
        if row["mode"].startswith("zstd") and row["cut"] == "B":
            continue
        key = (row["mode"], row["cut"])
        if key in out:
            raise ValueError(f"steer: duplicate cut {key}")
        out[key] = {"nextTurn": role(row, row["nextTurn"]), "nextStep": role(row, row["nextStep"]),
                    **{k: row[k] for k in ("users", "retry", "requeued", "modelRequests")}}
    return out


def compare_steer_baselines(base, directory):
    """The atomic move (#8) changes a cold start only inside a torn move. The claim cut also differs,
    because the original lacks claimed-input recovery (#2)."""
    before = steer_outcomes(json.loads((base / "steer.json").read_text()))
    after = steer_outcomes(json.loads((directory / "steer.json").read_text()))
    designated = {("jsonl", "B"), ("claim", "claim")}
    if before.keys() != after.keys() or {k for k in before if before[k] != after[k]} != designated:
        raise ValueError(f"steer: cold starts differ outside the torn move and the claim cut: "
                         f"{sorted(k for k in before if before.get(k) != after.get(k))}")
    print(f"steer: original vs patched cold starts differed on exactly {len(designated)}/{len(before)} cuts "
          "(the torn move and the claim cut)", flush=True)


# Tool-card fixes and the inputs each one is meant to change. Triggers follow the fix, not the observations.
def card_occurrences(mode, case):
    if mode == "cards":
        return [(s["key"]["turn"], s["key"]["step"], s["key"]["callId"]) for s in case["steps"]]
    if mode == "headers":
        return [(1, 1, "c")]
    # A window may hold only the result of an occurrence whose declaration lies outside it.
    found = []
    for e in window_entries(case):
        if "finish" in e:
            r = e["finish"]["result"]
            key = (r["turn"], r["step"], r["payload"]["id"])
        else:
            c = (e.get("declare") or e["start"])["call"]
            key = (c["turn"], c["step"], c["id"])
        if key not in found:
            found.append(key)
    return found


def reused(occurrences, same_turn):
    return any(a[2] == b[2] and a != b and (a[0] == b[0]) == same_turn
               for i, a in enumerate(occurrences) for b in occurrences[i + 1:])


def window_entries(case):
    return [e for page in case["pages"] for e in page]


def unstarted(mode, case):
    if mode == "cards":
        return False
    if mode == "headers":
        return "start" not in case["steps"]
    entries = window_entries(case)
    started = {(e["start"]["call"]["turn"], e["start"]["call"]["step"], e["start"]["call"]["id"])
               for e in entries if "start" in e}
    return (any(o not in started for o in card_occurrences(mode, case))
            or any(e.get("finish", {}).get("recovery") == "TOOL_NOT_STARTED" for e in entries))


def unknown_outcome(mode, case):
    if mode == "cards":
        return False
    if mode == "headers":
        return "start" in case["steps"]
    return any(e.get("finish", {}).get("recovery") == "TOOL_OUTCOME_UNKNOWN" for e in window_entries(case))


UI_FIXES = {
    # Issue 4: a call ID reused across turns or across steps of one turn.
    "Issue 4: Keep Web tool cards separate across turns and steps":
        lambda m, c: reused(card_occurrences(m, c), same_turn=False) or reused(card_occurrences(m, c), same_turn=True),
    # Issue 3: an unstarted card, a declaration paged in after its result, or an unknown outcome.
    "Issue 3: Recover tool card headers from their declarations":
        lambda m, c: unstarted(m, c) or unknown_outcome(m, c) or (m == "windows" and len(c["pages"]) > 1),
}
UI_MODES = {"cards": "--record", "headers": "--headers", "windows": "--windows-record"}


def record_ui(host, stage):
    out = {}
    for mode, flag in UI_MODES.items():
        run = subprocess.run(["node", "--import", host / "node_modules/tsx/dist/loader.mjs",
                              stage / "evidence/ui/unit35-paged-card/compare-windows.mjs", flag],
                             cwd=stage / "evidence/ui/unit35-paged-card", text=True, stdout=subprocess.PIPE, check=True,
                             env={**os.environ, "TSX_TSCONFIG_PATH": str(host / "tsconfig.json")})
        # Inputs are generated in a fixed order and may repeat; compare them by position.
        out[mode] = [(r["input"], r["output"]) for r in map(json.loads, run.stdout.splitlines())]
    return out


def attribute_ui_fixes(host, directory):
    """Record the tool-card component at every commit from the original revision to the pinned one.
    Each commit may change the cards only on the inputs its own fix targets; every other commit leaves
    them unchanged, and each card fix changes at least one input."""
    original, pinned = pinned_revision(False), pinned_revision(True)
    chain = [original] + subprocess.check_output(
        ["git", "rev-list", "--reverse", f"{original}..{pinned}"], cwd=host, text=True).split()
    stage = directory / "ui-chain"
    for path in ["evidence/ui/unit35-paged-card/compare-windows.mjs", "evidence/shared/compare-predictions.mjs",
                 "evidence/shared/probe-stream.mjs", "evidence/shared/record-inbox-recovery.mjs"]:
        (stage / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, stage / path)
    (stage / "upstream").symlink_to(host, target_is_directory=True)
    recordings = []
    try:
        for commit in chain:
            subprocess.run(["git", "checkout", "--quiet", "--force", "--detach", commit], cwd=host, check=True)
            recordings.append(record_ui(host, stage))
    finally:
        subprocess.run(["git", "checkout", "--quiet", "--force", "--detach", pinned], cwd=host, check=True)
        if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=host, text=True).strip() != pinned:
            raise ValueError("ui: the cached Host did not return to the pinned revision")
    seen = set()
    for commit, before, after in zip(chain[1:], recordings, recordings[1:]):
        subject = subprocess.check_output(["git", "log", "-1", "--format=%s", commit], cwd=host, text=True).strip()
        trigger = UI_FIXES.get(subject)
        counts = {}
        for mode in UI_MODES:
            if [i for i, _ in before[mode]] != [i for i, _ in after[mode]]:
                raise ValueError(f"ui {mode}: inputs changed at {commit[:10]}")
            changed = [i for (i, x), (_, y) in zip(before[mode], after[mode]) if x != y]
            outside = [i for i in changed if trigger is None or not trigger(mode, i)]
            if outside:
                raise ValueError(f"ui {mode}: {commit[:10]} {subject!r} changed {len(outside)} inputs outside its "
                                 f"fix, first {json.dumps(outside[0])[:400]}")
            if changed:
                counts[mode] = len(changed)
        if trigger is not None:
            if not counts:
                raise ValueError(f"ui: no recording exercises {subject!r}")
            seen.add(subject)
        print(f"ui {commit[:10]} {subject}: " + (", ".join(f"{m} {n}" for m, n in counts.items()) or "no card change"),
              flush=True)
    if seen != set(UI_FIXES):
        raise ValueError(f"ui: fixes missing from the pinned history: {sorted(set(UI_FIXES) - seen)}")
    sizes = ", ".join(f"{m} {len(recordings[0][m])}" for m in UI_MODES)
    print(f"ui: every tool-card difference across {len(chain) - 1} commits belongs to its own fix ({sizes} inputs)",
          flush=True)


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
                       env={**os.environ, "DSH_SNAPSHOT": "replay", "DSH_DURABLE_DISCARD": str(int(durable)),
                            **({"DSH_SESSION_DUMP": str(host / CRASH_LOGS)} if durable else {})})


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
    return rows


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
    if mode == "approvals":
        subject["compareErrors"] = True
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


def install_and_build(host, revision, patch=None):
    subprocess.run(["git", "clone", "--quiet", "--local", "--no-checkout", UPSTREAM, host], check=True)
    subprocess.run(["git", "checkout", "--quiet", "--detach", revision], cwd=host, check=True)
    if patch is not None:
        subprocess.run(["git", "apply", "--reverse", patch], cwd=host, check=True)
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


def build_key(revision, patch=None):
    node = subprocess.check_output(["node", "--version"], text=True).strip()
    applied = "" if patch is None else f"patch {hashlib.sha256(patch.read_bytes()).hexdigest()}\n"
    return f"revision {revision}\nnode {node}\n{applied}"


def host_name(revision, patch=None):
    """Cache entry name: the revision, or the revision plus the patch digest for a variant Host."""
    return revision if patch is None else f"{revision}-{hashlib.sha256(patch.read_bytes()).hexdigest()[:12]}"


def build_host(directory, patched, revision=None, patch=None):
    """A clean, built checkout of the pinned revision, optionally with `patch` reversed for the no-discard control. Cached builds
    are reused only when their recorded revision, patch and Node version match and the checkout
    resets to a clean tree."""
    revision = revision or pinned_revision(patched)
    name = host_name(revision, patch)
    cache = host_cache()
    if cache is None:
        host = directory / ("patched-host" if patched else "built-host")
        install_and_build(host, revision, patch)
        check_checkout(host, revision, patch)
        return host
    cache.mkdir(parents=True, exist_ok=True)
    lock(cache / f"{name}.lock")
    host, stamp = cache / name, cache / f"{name}.stamp"
    key = build_key(revision, patch)
    if stamp.exists() and stamp.read_text() == key and host.is_dir():
        # Undo anything a test left behind; build outputs and dependencies are ignored files and stay.
        subprocess.run(["git", "checkout", "--quiet", "--detach", "--force", revision], cwd=host, check=True)
        subprocess.run(["git", "clean", "-fdq"], cwd=host, check=True)
        if patch is not None:
            subprocess.run(["git", "apply", "--reverse", patch], cwd=host, check=True)
        check_checkout(host, revision, patch)
        print(f"build: reused cached Host {name[:25]} from {cache}", flush=True)
        return host
    stamp.unlink(missing_ok=True)
    shutil.rmtree(host, ignore_errors=True)
    install_and_build(host, revision, patch)
    check_checkout(host, revision, patch)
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
    "evidence/shared/probe-stream.mjs",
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
    ("headers", 24, 84, "evidence/ui/unit35-paged-card/compare-windows.mjs", "headers-original",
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
    (base / "steer.json").write_text(json.dumps(record_steer_recovery(source, False)))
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


def compare_baselines(base, directory, patched_host):
    """Original against patched recordings: equal where no fix applies, different exactly where one does."""
    original = observations(base / "await.jsonl", "await")
    new = observations(directory / "await.jsonl", "await")
    designated = {k for k in original if window_stop(json.loads(k))}
    if original.keys() != new.keys() or {k for k in original if original[k] != new[k]} != designated:
        raise ValueError("await: baseline differences did not match the designated in-window stops")
    print(f"await: original vs patched Host differed on exactly {len(designated)}/{len(original)} schedules", flush=True)
    compare_cold_repairs(base / "upstream", patched_host, directory)
    compare_steer_baselines(base, directory)
    attribute_ui_fixes(patched_host, directory)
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
    subprocess.run([patched / "node_modules/.bin/vitest", "run",
                    "packages/core/tools/tests/tools.spec.ts", "packages/core/agent-loop/tests/cancel.spec.ts",
                    "packages/core/agent/tests/archive-admission.spec.ts", "packages/subagent/subagent/tests/continuation.spec.ts",
                    "packages/acp/acp/tests/turns.spec.ts", "-t",
                    "PTC roots|replacement of .* before dispatch|while a discard flush|archive stop even|"
                    "checkpoint is still pending|discard receipt rejects"], cwd=patched, check=True)
    check_job_crash(patched, "patched")
    subprocess.run(["sh", ROOT / "evidence/gate/unit37-hook-identity/run.sh"], check=True,
                   env={**os.environ, "DSH_UNIT37_UPSTREAM": str(patched)})
    check_claim_crash(patched)
    subprocess.run([sys.executable, ROOT / "evidence/turns/unit17-stop-boundary/optional-discard/check.py",
                    "--patched-host", patched], check=True)
    print("claim crash: only the missing lane was restored across two cold opens", flush=True)
    (tmp / "steer.json").write_text(json.dumps(record_steer_recovery(patched, True)))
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
    record_and_check(smh, tmp, "headers", ROOT / "evidence/ui/unit35-paged-card/compare-windows.mjs", 24, 84,
                     previous=("headers-original", lambda i: "start" not in i["steps"]))
    certify_baseline(patched, tmp, True)
    return patched


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--original-into":
        # Child process: the original baseline, recorded into the parent's directory.
        _, protocol, smh = setup()
        record_original(smh, Path(sys.argv[2]), protocol)
        return
    inputs, protocol, smh = setup()
    prune_host_cache({pinned_revision(False), pinned_revision(True), host_name(pinned_revision(True), WITHOUT_DISCARD)})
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
            patched_host = record_patched(smh, tmp, inputs, protocol)
        except BaseException:
            finish_original(stop=True)
            raise
        status = finish_original(stop=False)
        if status != 0:
            raise SystemExit(f"original baseline recording failed with status {status}")
        print("== original against patched", flush=True)
        compare_baselines(base, tmp, patched_host)


if __name__ == "__main__":
    main()
