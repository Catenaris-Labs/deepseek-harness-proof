"""Measure a component comparison of units 9–52 with smh mutate under three oracles.

Usage: python3 evidence/shared/mutate-component.py UNIT OUTPUT_DIRECTORY [--modes ...]

The original TypeScript sources come from `git archive` of the pinned original revision.
Built outputs (`lib`) and dependencies are linked read-only from the cached original Host,
so a mutant reaches the comparison only through source files the fixture imports.
The unmutated script first records its cases; each mutant then runs the same script live
in probe mode on those inputs.
"""
import argparse
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import tempfile

from host_baseline import ROOT, UPSTREAM, pinned_revision

components = runpy.run_path(str(ROOT / "evidence/shared/check-component-judges.py"))
COMPARISONS = components["COMPARISONS"]
ADAPTER = components["ADAPTER"]

# unit: (hand-written patch directory, production source ranges for generated mutants)
MUTATIONS = {
    "9": ("evidence/approval/unit9-web-approval/bugs",
          ["packages/api/gateway/src/index.ts:521-574",
           "packages/api/gateway/src/index.ts:616-746"]),
    "15": ("evidence/approval/unit15-approval-recovery/bugs",
           ["packages/api/gateway/src/index.ts:468-501", "packages/api/gateway/src/index.ts:521-574",
            "packages/api/gateway/src/index.ts:679-740"]),
    "14-claims": ("evidence/turns/unit14-queue-claim/bugs",
                  ["packages/core/agent-loop/src/inbox.ts:108-118", "packages/core/agent-loop/src/inbox.ts:166-215"]),
    "14-changes": ("evidence/turns/unit14-queue-claim/bugs",
                   ["packages/api/session-controller/src/commands.ts:449-520", "packages/core/agent-loop/src/inbox.ts:139-156"]),
    "17": ("evidence/turns/unit17-stop-boundary/bugs",
           ["packages/core/tools/src/pipeline.ts:185-235", "packages/core/tools/src/pipeline.ts:255-300"]),
    "18": ("evidence/turns/unit18-model-stream-retry/bugs", ["packages/llm/llm-retry/src/index.ts:121-240"]),
    "19": ("evidence/recovery/unit19-tool-job-results/bugs",
           ["packages/jobs/jobs-local/src/index.ts:330-345", "packages/jobs/jobs-local/src/index.ts:486-498",
            "packages/jobs/jobs-local/src/index.ts:555-568", "packages/jobs/jobs-local/src/index.ts:619-660"]),
    "20-journal": ("evidence/recovery/unit20-result-stream-recovery/bugs",
                   ["packages/api/gateway/src/client/journal-stream.ts:313-345"]),
    "20-frames": ("evidence/recovery/unit20-result-stream-recovery/bugs",
                  ["packages/api/session-controller/src/client/sessions/assistant-stream.ts:109-220"]),
    "23": ("evidence/approval/unit23-approval-host-crash/bugs",
           ["packages/api/gateway/src/index.ts:468-501", "packages/api/gateway/src/index.ts:521-574",
            "packages/api/gateway/src/index.ts:685-705"]),
    "24-interaction": ("evidence/isolation/unit24-web-identity/bugs", ["packages/api/gateway/src/index.ts:468-501"]),
    "24-peer": ("evidence/isolation/unit24-web-identity/bugs", ["packages/api/gateway/src/index.ts:468-501"]),
    "28": ("evidence/agents/unit28-sibling-agents/bugs",
           ["packages/subagent/subagent/src/continuation-messages.ts:141-176",
            "packages/subagent/subagent/src/assistant-output.ts:22-75"]),
    "29": ("evidence/agents/unit29-sibling-cancel/bugs",
           ["packages/core/tools/src/pipeline.ts:140-175", "packages/core/tools/src/pipeline.ts:236-300"]),
    "39-framing": ("evidence/recovery/unit39-torn-result/bugs",
                   ["packages/session/session-persistence-jsonl/src/format.ts:417-522"]),
    "39-physical": ("evidence/recovery/unit39-torn-result/bugs",
                    ["packages/session/session-persistence-jsonl/src/format.ts:417-522"]),
    "42": ("evidence/turns/unit42-manual-retry/bugs", ["packages/api/session-controller/src/continuation.ts:9-60"]),
    "44": ("evidence/isolation/unit44-ptc-budgets/bugs", ["packages/ptc-runtime/ptc-runtime-node/src/output-ledger.ts:5-70"]),
    "45": ("evidence/delivery/unit45-large-delivery/bugs",
           ["packages/api/workspace-files/src/index.ts:303-319", "packages/fs/fs-local/src/index.ts:198-222"]),
    "47": ("evidence/delivery/unit47-helper-delivery/bugs", ["packages/ssh/fs-ssh/src/index.ts:66-68", "packages/ssh/fs-ssh/src/index.ts:116-123"]),
    "52": ("evidence/approval/unit52-ptc-child-consent/bugs", ["packages/api/gateway/src/index.ts:679-740"]),
    "49-contract": ("evidence/gate/unit49-tool-contract/bugs",
                    ["packages/core/tools/src/pipeline.ts:185-235", "packages/core/tools/src/index.ts:162-298"]),
    "49-lineage": ("evidence/gate/unit49-tool-contract/bugs", ["packages/core/tools/src/pipeline.ts:117-165"]),
    "49-fixed-view": ("evidence/gate/unit49-tool-contract/bugs",
                      ["packages/core/tools/src/index.ts:282-298", "packages/core/tools/src/index.ts:393-401"]),
    "41-windows": ("evidence/ui/unit41-live-pagination/bugs",
                   ["packages/client/ui-conversation/src/client/conversation/assembler.ts:251-380"]),
    "41-redelivery": ("evidence/ui/unit41-live-pagination/bugs",
                      ["packages/client/ui-conversation/src/client/conversation/assembler.ts:251-380"]),
    # The original itself reproduces issues 3 and 4 here; generated mutants only.
    "35": ("evidence/ui/unit35-paged-card/bugs",
           ["packages/client/ui-chat/src/client/conversation-nodes/tool.ts",
            "packages/client/ui-conversation/src/client/conversation/location-index.ts"]),
    "34": ("evidence/recovery/unit34-unstarted-step/bugs",
           ["packages/core/session/src/fork.ts:21-30", "packages/core/session/src/repair.ts:53-200"]),
    "31": ("evidence/agents/unit31-same-turn-calls/bugs",
           ["packages/session/session-format-v3-to-v4/src/relationships.ts:85-200"]),
    "40": ("evidence/recovery/unit40-job-follow/bugs", ["packages/jobs/jobs-local/src/ring.ts:25-112"]),
    # The original reproduces issues 2 and 6 here; generated mutants only, against that baseline.
    "21-restores": ("evidence/recovery/unit21-host-crash-recovery/bugs", ["packages/core/session/src/repair.ts:53-200"]),
    "21-targets": ("evidence/recovery/unit21-host-crash-recovery/bugs", ["packages/core/session/src/repair.ts:53-200"]),
    "23-decisions": ("evidence/approval/unit23-approval-host-crash/bugs-repair", ["packages/core/session/src/repair.ts:53-200"]),
    "22": ("evidence/delivery/unit22-file-delivery/bugs", ["packages/api/workspace-files/src/index.ts:296-319"]),
    "25-version": ("evidence/isolation/unit25-revocation/bugs", ["packages/api/session-controller/src/media-references.ts:25-60"]),
    "48": ("evidence/delivery/unit48-desktop-handoff/bugs", ["packages/client/ui-deliverables/src/present-open.ts:70-127"]),
    "24-policy": ("evidence/isolation/unit24-web-identity/bugs-policy",
                  ["packages/experimental/liveshare/src/host/viewer-access-policy.ts:298-557"]),
    "24-routes": ("evidence/isolation/unit24-web-identity/bugs-policy",
                  ["packages/client/connection/src/rpc-host.ts"]),
    "25-jobs": ("evidence/isolation/unit25-revocation/bugs-jobs",
                ["packages/experimental/liveshare/src/host/viewer-access-policy.ts:132-180",
                 "packages/experimental/liveshare/src/host/viewer-access-policy.ts:470-557"]),
    "26": ("evidence/gate/unit26-call-identity/bugs",
           ["packages/core/tools/src/pipeline.ts:117-235", "packages/core/tools/src/pipeline.ts:300-345"]),
    "37": ("evidence/gate/unit37-hook-identity/bugs",
           ["packages/core/tools/src/pipeline.ts:117-235", "packages/core/tools/src/pipeline.ts:300-345"]),
    "10": ("evidence/approval/unit10-auto-review-switch/bugs",
           ["packages/experimental/auto-review/src/index.ts:700-780"]),
    "11": ("evidence/approval/unit11-auto-review-reload/bugs",
           ["packages/experimental/auto-review/src/index.ts:741-802"]),
    "12": ("evidence/gate/unit12-tool-removal/bugs",
           ["packages/core/tools/src/pipeline.ts:263-292", "packages/core/agent-loop/src/index.ts:494-530"]),
    "16": ("evidence/approval/unit16-auto-review-failure/bugs",
           ["packages/experimental/auto-review/src/index.ts:614-668",
            "packages/experimental/auto-review/src/index.ts:700-780"]),
    "27": ("evidence/agents/unit27-concurrent-lineage/bugs", ["packages/core/tool-executor-ptc/src/ptc.ts:470-560"]),
    # The original reproduces issue 4 here (cards); patches and mutants change the Host only.
    "30": ("evidence/agents/unit30-child-rewake/bugs",
           ["packages/core/tools/src/pipeline.ts:263-292",
            "packages/subagent/subagent/src/continuation-messages.ts:141-176"]),
    # The original reproduces issues 1 and 4 here (cards); patches and mutants change the
    # Host's admission of a batch that repeats a call ID, which decides what K1 reads back.
    "32": ("evidence/recovery/unit32-call-restart/bugs",
           ["packages/core/tools/src/executor.ts:50-64", "packages/core/agent-loop/src/agent.ts:646-656"]),
    # The original reproduces issue 4 here (cards); patches and mutants change cold repair.
    "33": ("evidence/recovery/unit33-interrupted-step/bugs", ["packages/core/session/src/repair.ts:53-200"]),
    # The original reproduces issues 3 and 4 here (cards); the Host side is unit 33's recovery.
    "36": ("evidence/recovery/unit33-interrupted-step/bugs", ["packages/core/session/src/repair.ts:53-200"]),
    # The original reproduces issue 9 here (no settlement for a job running at the crash).
    "38": ("evidence/recovery/unit38-job-host-crash/bugs",
           ["packages/jobs/jobs-local/src/index.ts:500-512", "packages/jobs/jobs-local/src/index.ts:619-645"]),
    "43": ("evidence/turns/unit43-external-stop/bugs", ["packages/core/tools/src/pipeline.ts:263-292"]),
    # D1 shares unit 13's request deduplication; D3 shares unit 33's cold repair.
    "46": ("evidence/turns/unit13-prompt-dedup/bugs",
           ["packages/api/session-controller/src/commands.ts:323-416", "packages/core/session/src/repair.ts:53-200"]),
    "50": ("evidence/isolation/unit50-ptc-network/bugs", ["packages/ptc-runtime/ptc-runtime-node/src/worker.ts:300-320"]),
    "51": ("evidence/isolation/unit51-ptc-admission/bugs",
           ["packages/ptc-runtime/ptc-runtime-node/src/worker.ts:300-320",
            "packages/ptc-runtime/ptc-runtime-node/src/worker.ts:365-390"]),
    "13": ("evidence/turns/unit13-prompt-dedup/bugs",
           ["packages/api/session-controller/src/commands.ts:323-416"]),
}


# A Vitest suite on the real Host also needs the applications, the Web lane's config
# and the snapshot fixtures; built client bundles are linked like `lib`.
E2E_PATHS = ["apps", "native", "snapshots", "vitest.config.ts", "vitest.web.config.ts", "vitest.shared.ts", "tsconfig.host.json",
             "tsconfig.client.json", "tsconfig.base.client.json", "tsconfig.node.base.json", "pnpm-workspace.yaml"]


def stage_original(stage, host, rev, e2e=False):
    tree = stage / "upstream"
    tree.mkdir()
    archive = subprocess.Popen(["git", "-C", UPSTREAM, "archive", rev, "packages", "vendor", "scripts",
                                "package.json", "tsconfig.json", "tsconfig.base.json", *(E2E_PATHS if e2e else [])],
                               stdout=subprocess.PIPE)
    subprocess.run(["tar", "-x", "-C", tree], stdin=archive.stdout, check=True)
    archive.stdout.close()
    if archive.wait():
        raise RuntimeError("git archive failed")
    if e2e:
        # A suite on the real Host imports workspace packages by name through pnpm's
        # relative links. Copy the links themselves, so they resolve inside the stage and
        # a mutated package is the one every importer loads; third-party packages stay linked.
        (tree / "node_modules").mkdir()
        for entry in (host / "node_modules").iterdir():
            if entry.name == "@deepseek-ai":
                shutil.copytree(entry, tree / "node_modules" / entry.name, symlinks=True)
            else:
                (tree / "node_modules" / entry.name).symlink_to(entry)
        for sub in [*host.glob("packages/*/*/node_modules"), *host.glob("vendor/*/node_modules"),
                    *host.glob("apps/*/node_modules"), *host.glob("native/*/packages/*/node_modules")]:
            dest = tree / sub.relative_to(host)
            if dest.parent.is_dir() and not dest.exists():
                shutil.copytree(sub, dest, symlinks=True)
        # Node resolves a module's imports from its real path. A Host process started from
        # a linked `apps/cli/lib` would load every workspace package from the original
        # Host, so built code is copied as well; only the static Web bundle stays linked.
        for sub in [*host.glob("packages/*/*/lib"), *host.glob("vendor/*/lib"), *host.glob("apps/*/lib"),
                    *host.glob("native/*/packages/*/lib")]:
            dest = tree / sub.relative_to(host)
            if dest.parent.is_dir() and not dest.exists():
                shutil.copytree(sub, dest, symlinks=True)
        # Native binaries and the client build record are built outside `lib`.
        for sub in [*host.glob("native/*/packages/*/bin"), *host.glob(".dsh-build")]:
            dest = tree / sub.relative_to(host)
            if dest.parent.is_dir() and not dest.exists():
                dest.symlink_to(sub)
    else:
        (tree / "node_modules").symlink_to(host / "node_modules")
    for sub in [*host.glob("packages/*/*/node_modules"), *host.glob("packages/*/*/lib"),
                *host.glob("vendor/*/node_modules"), *host.glob("vendor/*/lib"),
                *(sub for pattern in ("apps/*/node_modules", "apps/*/dist", "apps/*/lib",
                                      "native/*/packages/*/node_modules", "native/*/packages/*/lib")
                  for sub in (host.glob(pattern) if e2e else []))]:
        dest = tree / sub.relative_to(host)
        if dest.parent.is_dir() and not dest.exists():
            dest.symlink_to(sub)
    (stage / "lean").symlink_to(ROOT / "lean", target_is_directory=True)
    shutil.copytree(ROOT / "evidence/shared", stage / "evidence/shared",
                    ignore=shutil.ignore_patterns("__pycache__"))


def own_builds(tree, host, packages):
    """Give each package a writable copy of its Host build, so `rebuild-packages.py`
    can replace the bundle a suite on the real Host loads with one built from a mutant."""
    for package in sorted(packages):
        lib = tree / package / "lib"
        if lib.is_symlink():
            lib.unlink()
        if not lib.exists():
            shutil.copytree(host / package / "lib", lib, symlinks=True)


def mutated_packages(sources, patches):
    """Package directories (`packages/<group>/<name>`) that a source range or patch changes."""
    files = [s.split(":")[0] for s in sources]
    for patch in patches:
        files += [line[4:].split()[0].removeprefix("upstream/") for line in patch.read_text().splitlines()
                  if line.startswith("+++ ")]
    return {"/".join(Path(f).parts[:3]) for f in files if f.startswith("packages/")}


def run(key, out, modes):
    # A comparison whose original answers vary between runs mutates the patched sources.
    patched = COMPARISONS[key].get("mutate") == "patched"
    rev = pinned_revision(patched)
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "deepseek-harness-proof/hosts"
    host = UPSTREAM.resolve() if patched else Path(os.environ.get("HOST_CACHE", cache)).resolve() / rev
    if subprocess.check_output(["git", "-C", host, "rev-parse", "HEAD"], text=True).strip() != rev:
        raise ValueError("Wrong cached Host")
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    if subprocess.check_output(["git", "-C", smh.parents[1], "rev-parse", "HEAD"], text=True).strip() != (ROOT / "smh.rev").read_text().strip():
        raise ValueError("Wrong smh revision")
    c = COMPARISONS[key]
    unit, flag, binary, adapter, judge = (c[k] for k in ("unit", "flag", "binary", "adapter", "judge"))
    script = c.get("script")
    bugs, sources = MUTATIONS[key]
    label = ("patched-" if patched else "original-") + rev[:7]
    with tempfile.TemporaryDirectory(prefix="component-" + key) as tmp:
        stage = Path(tmp).resolve()
        stage_original(stage, host, rev, e2e="e2e" in c)
        patches = sorted((ROOT / bugs).glob("*.diff")) if (ROOT / bugs).is_dir() else []
        rebuilt = sorted(mutated_packages(sources, patches)) if "e2e" in c else []
        if rebuilt:
            own_builds(stage / "upstream", host, rebuilt)
        work = stage / unit
        # A shared comparison lives in evidence/shared, which the stage already holds.
        shutil.copytree(ROOT / unit, work, ignore=shutil.ignore_patterns("mutate.*", "*.log", "bugs"),
                        dirs_exist_ok=True)
        for other in c.get("with", []):
            shutil.copytree(ROOT / other, stage / other, ignore=shutil.ignore_patterns("mutate.*", "*.log", "bugs"),
                            dirs_exist_ok=True)
        depth = "/".join([".."] * len(Path(unit).parts))
        cases = work / "cases.jsonl"
        if "e2e" in c:
            # Vitest owns standard input and output; see e2e-implementation.py.
            suite = ["python3", f"{depth}/evidence/shared/rebuild-packages.py", f"{depth}/upstream", *rebuilt, "--",
                     "env", *c.get("env", []), "sh", c["e2e"]]
            live = ["python3", f"{depth}/evidence/shared/e2e-implementation.py", flag, *suite]
            recording = ["env", "SMH_MODE=record", f"SMH_FLAG={flag}", f"SMH_RECORD={cases}", *suite]
        else:
            live = ["env", "SMH_MODE=probe", f"SMH_FLAG={flag}", f"TSX_TSCONFIG_PATH={depth}/upstream/tsconfig.json",
                    "node", "--import", f"{depth}/upstream/node_modules/tsx/dist/loader.mjs", script]
            recording = ["env", "SMH_MODE=record", f"SMH_RECORD={cases}", *live[2:]]
        subprocess.run(recording, cwd=work, check=True, stdout=subprocess.DEVNULL)
        lean = str(ROOT / binary)
        # The same model command as the two-version check: a patched checkout of a unit with a
        # `fixed` variant is compared with that variant.
        semantics = components["semantics_command"](c, label)
        config = {"cases": cases.name, "recorded": "recorded-unmutated", "compareErrors": True,
                  "semantics": shlex.join(semantics), "judge": shlex.join([lean, judge]),
                  "implementations": {label: shlex.join(live)}}
        config["observe"] = components["observed"](c)
        if "e2e" in c:
            config.update(timeout=3600, jobs=1)
        (work / "smh.json").write_text(json.dumps(config))

        def invoke(args, log):
            with log.open("w") as file:
                result = subprocess.run([smh, *args], cwd=stage, stdout=file, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(log.read_text()[-3000:])

        common = ["--impl", label]
        if not patched and c.get("expect", {}).get("original"):
            # The original reproduces a recorded finding: its known differences and
            # rejections form the baseline, so only a mutant's further changes count.
            baseline = out / f"{key}-baseline.json"
            with (out / f"{key}-baseline.log").open("w") as file:
                subprocess.run([smh, "check", work / "smh.json", "--report", baseline], cwd=stage,
                               stdout=file, stderr=subprocess.STDOUT)
            common += ["--baseline", baseline]
        for mode, overrides in [("model", ["--judge", ""]), ("judge", ["--semantics", ""]), ("both", [])]:
            if mode in modes and patches:
                report = out / f"{key}-{mode}.json"
                print("running", report.name, flush=True)
                invoke(["mutate", work / "smh.json", *common, *overrides,
                        *[v for p in patches for v in ("--patch", p)], "--report", report], report.with_suffix(".log"))
        if "source" in modes:
            report = out / f"{key}-source.json"
            print("running", report.name, flush=True)
            invoke(["mutate", work / "smh.json", *common,
                    *[v for s in sources for v in ("--source", "upstream/" + s)], "--report", report],
                   report.with_suffix(".log"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit", choices=MUTATIONS)
    parser.add_argument("output", type=Path)
    parser.add_argument("--modes", nargs="+", choices=["model", "judge", "both", "source"],
                        default=["model", "judge", "both", "source"])
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    run(args.unit, args.output.resolve(), args.modes)
