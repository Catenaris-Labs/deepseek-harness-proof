"""Run a unit's three mutation oracles against an isolated original source tree.

Usage: python3 evidence/shared/mutate-a-tier.py UNIT OUTPUT_DIRECTORY
UNIT is one of 1, 2, 3, 4, 5, 6, 7, 8, side. Reports and worker checkouts are local only.
"""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

from host_baseline import ROOT, UPSTREAM, pinned_revision

# The production ranges and generated-input samples used for the earlier study.
# Handwritten patches use the exhaustive domain under every oracle.
UNITS = {
    "1": ("gate/unit1-gate", "unit1-semantics", "late", "judge-rules",
          ["core/tools/src/pipeline.ts:117-345", "core/tools/src/pipeline.ts:453-494", "core/tools/src/index.ts:393-401"], []),
    "2": ("gate/unit2-visibility", "unit2-semantics", "chain", "judge-chain",
          ["core/tools/src/index.ts:78-86", "core/tools/src/index.ts:162-298"], ["--sample", "8000", "--seed", "2"]),
    "3": ("gate/unit3-ptc", "unit3-semantics", "late", "judge-late",
          ["core/tool-executor-ptc/src/index.ts:30-37", "core/tool-executor-ptc/src/ptc.ts:463-560",
           "core/tool-executor-ptc/src/ptc.ts:640-650"], ["--sample", "2000", "--seed", "4"]),
    "4": ("gate/unit4-args", "unit4-judge", "", "judge-frozen",
          ["core/tools/src/pipeline.ts:117-183", "core/tools/src/batch.ts:243-250"], []),
    "5": ("approval/unit5-approval-binding", "unit5-semantics", "", "judge",
          ["sdk/server/src/server.ts:127-145", "sdk/protocol/src/transport.ts:126-160",
           "sdk/protocol/src/transport.ts:246-260", "interaction/user-approval/src/index.ts:243-335"], []),
    "6": ("isolation/unit6-sandbox-failure", "unit6-semantics", "", "judge",
          ["shell/bash-sandbox/src/index.ts:89-132"], []),
    "7": ("isolation/unit7-session-isolation", "unit7-semantics", "", "judge",
          ["sandbox/sandbox-policy/src/index.ts:212-223", "sandbox/sandbox-policy/src/index.ts:252-268",
           "fs/tool-fs/src/write.ts:113-128", "fs/fs-sandbox/src/index.ts:156-174"], []),
    "8": ("isolation/unit8-network-isolation", "unit8-semantics", "", "judge",
          ["sandbox/sandbox-local/src/profiles.ts:53-60", "shell/bash-sandbox/src/index.ts:89-104",
           "core/tools/src/index.ts:388-401"], []),
    "side": ("gate/side-lookup", "side-judge", "semantics", "judge-documented",
             ["core/tools/src/pipeline.ts:275-284", "core/tools/src/index.ts:282-298"], []),
}


def stage_original(stage, host, rev):
    tree = stage / "upstream"
    tree.mkdir()
    # Only production source files are mutated. Dependencies are mounted read-only
    # by convention; tsconfig aliases resolve first-party packages inside the copy.
    archive = subprocess.Popen(["git", "-C", UPSTREAM, "archive", rev, "packages", "vendor", "scripts",
                                "package.json", "tsconfig.json", "tsconfig.base.json"], stdout=subprocess.PIPE)
    subprocess.run(["tar", "-x", "-C", tree], stdin=archive.stdout, check=True)
    archive.stdout.close()
    if archive.wait():
        raise RuntimeError("git archive failed")
    (tree / "node_modules").symlink_to(host / "node_modules")
    for sub in host.glob("packages/*/*/node_modules"):
        dest = tree / sub.relative_to(host)
        if dest.parent.is_dir():
            dest.symlink_to(sub)


def run(key, out, modes):
    rev = pinned_revision(False)
    cache = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "deepseek-harness-proof/hosts"
    host = Path(os.environ.get("HOST_CACHE", cache)).resolve() / rev
    if not (host / "node_modules/.bin/tsx").is_file():
        raise ValueError(f"Run the Host build with persistent caching first; missing tsx in {host}")
    label = "original-" + rev[:7]
    if subprocess.check_output(["git", "-C", host, "rev-parse", "HEAD"], text=True).strip() != rev:
        raise ValueError("Wrong cached original Host")
    smh = Path(os.environ.get("SMH", ROOT.parent / "semantic-modeling-harness/bin/smh")).resolve()
    if subprocess.check_output(["git", "-C", smh.parents[1], "rev-parse", "HEAD"], text=True).strip() != (ROOT / "smh.rev").read_text().strip():
        raise ValueError("Wrong smh revision")
    name, executable, variant, rule, ranges, sample = UNITS[key]
    unit = Path("evidence") / name
    lean = ROOT / "lean/properties" / name
    exe = str(lean / ".lake/build/bin" / executable)
    with tempfile.TemporaryDirectory(prefix="a-tier-" + key) as tmp:
        stage = Path(tmp).resolve()
        stage_original(stage, host, rev)
        work = stage / unit
        work.mkdir(parents=True)
        for f in ("domain.json", "package.json", "probe.ts", "network-seatbelt.ts", "connect.mjs"):
            if (ROOT / unit / f).exists():
                shutil.copy(ROOT / unit / f, work)
        helper = Path("evidence/shared/probe-stream.mjs")
        (stage / helper.parent).mkdir()
        shutil.copy(ROOT / helper, stage / helper)
        tsx = ["../../../upstream/node_modules/.bin/tsx", "--tsconfig", "../../../upstream/tsconfig.json"]
        (work / "resolve.cts").write_text("console.log(require.resolve('@deepseek-ai/dsh-tools'))\n")
        resolved = subprocess.check_output([*tsx, "resolve.cts"], cwd=work, text=True).strip()
        if (stage / "upstream").resolve() not in Path(resolved).resolve().parents:
            raise ValueError(f"Probe resolved outside the temporary source tree: {resolved}")
        cfg = dict(domain="domain.json", jobs=4, implementations={label: shlex.join([*tsx, "probe.ts"])},
                   semantics=shlex.join([exe, variant] if variant else [exe]), judge=shlex.join([exe, rule]))
        if key == "2":
            cfg["precondition"] = shlex.join([exe, "precondition"])
        if key == "4":
            # Reuse exactly the Lean function checked by the original runtime certificate.
            cfg["semantics"] = shlex.join(["python3", str(ROOT / "evidence/shared/run-argument-model.py"), "original"])
        config = work / "smh.json"
        config.write_text(json.dumps(cfg))
        # Unit 7 refuses fixtures under the system temporary directory.
        env = {**os.environ, "DSH_UNIT7_FIXTURE_PARENT": str(ROOT / "evidence/isolation/unit7-session-isolation")}
        def invoke(args, log, allowed=(0,)):
            with log.open("w") as file:
                result = subprocess.run([smh, *args], cwd=stage, stdout=file, stderr=subprocess.STDOUT, env=env)
            if result.returncode not in allowed:
                raise RuntimeError(log.read_text()[-3000:])
        patches = sorted((ROOT / unit / "bugs").glob("*.diff")) if key != "side" else [
            ROOT / "evidence/gate/unit2-visibility/bugs/bug-snapshot-by-name.diff"]
        def original_exceptions(mode, overrides):
            if key != "4" or mode == "model":
                return []
            baseline = out / f"{key}-{mode}-baseline.json"
            invoke(["check", config, *overrides, "--report", baseline], baseline.with_suffix(".log"), (1,))
            r = json.loads(baseline.read_text())["results"][label]
            if r["rejectionCount"] != 170 or r["mismatchCount"] or r["truncated"]:
                raise ValueError("original issue 5 changed")
            return ["--baseline", baseline]

        for mode, overrides in [("model", ["--judge", ""]), ("judge", ["--semantics", ""]), ("both", [])]:
            if mode not in modes:
                continue
            flags = [*overrides, *original_exceptions(mode, overrides)]
            report = out / f"{key}-{mode}.json"
            print("running", report.name, flush=True)
            invoke(["mutate", config, *flags, *[v for p in patches for v in ("--patch", p)],
                    "--report", report], report.with_suffix(".log"))
        sources = [value for span in ranges for value in ("--source", "upstream/packages/" + span)]
        if key == "4" and "identity-source" in modes:
            for filename in ("identity-domain.json", "identity-probe.ts"):
                shutil.copy(ROOT / unit / filename, work)
            identity_config = json.loads((ROOT / unit / "identity.smh.json").read_text())
            identity_config["implementations"] = {label: identity_config["implementations"]["ordinary"]}
            identity_config["semantics"] = shlex.join([exe, "--identity"])
            identity = work / "identity.smh.json"
            identity.write_text(json.dumps(identity_config))
            report = out / "4-identity-source.json"
            print("running", report.name, flush=True)
            invoke(["mutate", identity, *sources, "--report", report], report.with_suffix(".log"))
        if "source" not in modes:
            return
        report = out / f"{key}-source.json"
        flags = original_exceptions("both", []) if "both" not in modes else (
            ["--baseline", out / "4-both-baseline.json"] if key == "4" else [])
        print("running", report.name, flush=True)
        invoke(["mutate", config, *flags, *sample,
                *sources,
                "--report", report], report.with_suffix(".log"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit", choices=UNITS)
    parser.add_argument("output", type=Path)
    parser.add_argument("--modes", nargs="+", choices=["model", "judge", "both", "source", "identity-source"],
                        default=["model", "judge", "both", "source", "identity-source"])
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    run(args.unit, args.output.resolve(), args.modes)
