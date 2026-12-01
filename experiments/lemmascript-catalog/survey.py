"""Run stock lsc on the production module candidates for each catalog entry."""
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

# Shared-model and regression properties compose parts of the same units.
RELATED = {
    "approval-decided": [5, 23], "batch-readback": [31], "cards-by-occurrence": [30, 35],
    "consent-levels": [3, 52], "delivery-bytes": [22, 25], "execution-identity": [4],
    "interleavings": [8, 43, 50], "await-commutes": [13, 14, 46], "cancel-keeps-claimed": [46],
    "job-lifetime": [19, 38], "job-settlement": [38], "joint-admission": [6, 7, 8, 50],
    "journal-projection": [1, 5, 14], "process-io": [], "prompt-delivery": [13, 21],
    "ptc-lineage": [3, 27], "restart": [21, 23, 34], "retired-call": [29, 30, 43],
    "steer-crash": [14, 21], "stopped-call-ends": [43], "stopped-child": [29],
    "version-link": [25], "duplicate-batch": [31], "cold-restart": [21, 23],
    "cancel-window": [46], "cards": [30, 35], "steer": [14, 21], "job-audit": [38],
    "ui-commits": [30, 34, 35, 36],
}


def run():
    props = json.loads((ROOT / "spec/properties.json").read_text())
    folders = {}
    for line in (HERE / "sources.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, slots = line.split("\t")
            folders[name] = set(slots.split())
    by_prop = {}
    for row in props:
        units = {str(row["unit"])} if row["unit"] is not None else {
            str(n) for n in RELATED[row["id"].split(".")[1]]}
        sources = sorted(f for f, scope in folders.items() if scope & units)
        if not sources and row["id"] != "model.process-io":
            raise ValueError("missing implementation entry for " + row["id"])
        by_prop[row["id"]] = sources
    upstream = ROOT / "upstream"
    originals = (ROOT / "evidence/baseline/original.rev").read_text().strip()
    fixed = subprocess.check_output(["git", "rev-parse", "HEAD:upstream"], cwd=ROOT, text=True).strip()
    compiler = Path(os.environ["LSC_ROOT"]).resolve() / "tools/dist/lsc.js"
    lean_env = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=compiler.parents[2], text=True).strip()
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=compiler.parents[2], text=True).strip()
    tool_env = {**os.environ, "ELAN_TOOLCHAIN": (compiler.parents[2] / "lean-toolchain").read_text().strip()}
    results = {}
    with tempfile.TemporaryDirectory() as scratch:
        for label, commit in [("original", originals), ("fixed", fixed)]:
            tree = Path(scratch) / label
            subprocess.run(["git", "clone", "-q", "--local", "--no-hardlinks", "--no-checkout", str(upstream), str(tree)], check=True)
            subprocess.run(["git", "checkout", "-q", "--detach", commit], cwd=tree, check=True)

            def probe(name):
                source = tree / "packages" / name
                if not source.exists():
                    return name, {"kind": "absent"}
                proc = subprocess.run(["node", str(compiler), "gen", "--backend=lean", str(source)],
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                if not proc.returncode:
                    out = source.with_suffix(".def.lean")
                    if not out.exists():
                        raise RuntimeError(f"lsc produced no definitions for {name}")
                    methods = re.findall(r"^method ([^ (]+)", out.read_text(), re.M)
                    status = {"kind": "emitted", "methods": methods}
                    # Compile modules with colliding basenames in their own output directory.
                    for part in ("types", "def"):
                        mod = source.with_suffix("." + part + ".lean")
                        if not mod.exists():
                            continue
                        checked = subprocess.run([lean, "--root=" + str(source.parent), "-o",
                                                  str(mod.with_suffix(".olean")), str(mod)],
                                                 cwd=source.parent, env={**tool_env,
                                                 "LEAN_PATH": str(source.parent) + os.pathsep + lean_env},
                                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                        if checked.returncode:
                            errors = [s for s in checked.stdout.splitlines() if "error" in s.lower()]
                            status["lean"] = (errors or checked.stdout.splitlines() or ["compiler failed"])[0].replace(str(tree) + "/", "").replace(str(compiler.parents[2]) + "/", "LSC_ROOT/")
                            break
                    else:
                        status["lean"] = "passed"
                    return name, status
                lines = [s.strip() for s in proc.stdout.splitlines() if s.strip()]
                reason = next((s for s in lines if re.match(r"(Error:|ERROR:|Unsupported |TypeError:)", s)), None)
                if reason is None:
                    reason = lines[0]
                reason = reason.replace(str(tree) + "/", "").replace(str(compiler.parent) + "/", "")
                return name, {"kind": "rejected", "diagnostic": reason}
            # Separate processes keep lsc errors isolated and bound memory usage.
            with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
                results[label] = dict(pool.map(probe, sorted(folders)))
    checkout = compiler.parents[2]
    tool = {"version": json.loads((checkout / "package.json").read_text())["version"],
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip(),
            "lean": tool_env["ELAN_TOOLCHAIN"]}
    print(json.dumps({"lemmascript": tool, "commits": {"original": originals, "fixed": fixed},
                      "modules": results, "properties": by_prop}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    run()
