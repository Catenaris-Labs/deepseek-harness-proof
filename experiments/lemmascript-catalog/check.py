"""Build the source projections and check the registered transfer proofs."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROGRAMS = [
    ("gate", "GateProgram", "GateBridge"),
    ("visibility", "VisibilityProgram", "VisibilityBridge"),
    ("jobs", "JobProgram", "JobBridge"),
    ("settlement", "SettlementProgram", "SettlementBridge"),
    ("observations", "Observations", "ObservationBridge"),
    ("reservations", "ReservationProgram", "ReservationBridge"),
    ("closers", "CloserProgram", "CloserBridge"),
    ("download", "DownloadProgram", "DownloadBridge"),
    ("move", "MoveProgram", "MoveBridge"),
    ("identity", "IdentityProgram", "IdentityBridge"),
]


def mappings():
    rows = [line.split() for line in (HERE / "bridges.tsv").read_text().splitlines()
            if line and not line.startswith("#")]
    mapping = dict(rows)
    if len(mapping) != len(rows):
        raise ValueError("duplicate registered declaration")
    return mapping


def write_check(directory):
    mapping = mappings()
    props = json.loads((ROOT / "spec/properties.json").read_text())
    names = {name for p in props for k in ("theorems", "counterexamples") for name in p.get(k, [])}
    if set(mapping) - names:
        raise ValueError("entry is not in the upstream catalog")
    source = "\n".join("import " + name for name in ["PromptBridge", *(p[2] for p in PROGRAMS)])
    source += """
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Elab.Command
open Lean Elab Command

private def generatedModules : List Name := [GENERATED_MODULES]

/-- Follow definitions in the experimental bridge from the result type to an
    lsc-generated pure function. The old catalog and Lean library are leaves. -/
private def reachesGenerated (env : Environment) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, name => Id.run do
      let text := name.toString
      if text.startsWith "Pure." then
        let some idx := env.getModuleIdxFor? name | return false
        return generatedModules.contains env.header.moduleNames[idx]!
      unless text.startsWith "Dsh" || text.startsWith "_private." do return false
      let some info := env.find? name | return false
      return info.getUsedConstantsAsSet.toList.any (reachesGenerated env fuel)

private def checkTransfer (old newName : Name) : CommandElabM Unit := do
  let some (.thmInfo info) := (← getEnv).find? newName | throwError "missing theorem {newName}"
  let env ← getEnv
  unless info.type.getUsedConstants.any (reachesGenerated env 16) do
    throwError "result type of {newName} does not observe an lsc definition"
  unless info.value.getUsedConstantsAsSet.contains old do
    throwError "{newName} does not use registered theorem {old}"
  for ax in ← collectAxioms newName do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in {newName}"

run_cmd
"""
    modules = ["inbox", "RecoveryProgram", *(program for _, program, _ in PROGRAMS)]
    source = source.replace("GENERATED_MODULES", ", ".join(f"`«{mod}.types»" for mod in modules))
    source += "".join(f"  checkTransfer `{old} `{new}\n" for old, new in mapping.items())
    (directory / "CheckTransfers.lean").write_text(source)
    return len(mapping), len(names)


def run(inbox):
    lsc = Path(os.environ["LSC_ROOT"]).resolve()
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        library = work / "library"
        subprocess.run([sys.executable, HERE / "audit.py", "--keep-build", library], check=True)
        subprocess.run([sys.executable, HERE / "coverage.py"], check=True)
        generated = work / "generated"
        generated.mkdir()
        compiler = lsc / "tools/dist/lsc.js"
        # Re-elaborate the inbox bridge against the exact same catalog library.
        shutil.copyfile(HERE.parent / "lemmascript-inbox/full/PromptBridge.lean", generated / "PromptBridge.lean")
        for extractor, program, bridge in PROGRAMS:
            subprocess.run(["node", HERE / f"extract-{extractor}.cjs", lsc, ROOT / "upstream", generated], check=True)
            subprocess.run(["node", compiler, "gen", "--backend=lean", program + ".ts"], cwd=generated, check=True)
            shutil.copyfile(HERE / (bridge + ".lean"), generated / (bridge + ".lean"))
        subprocess.run(["node", HERE / "compare.cjs", lsc, ROOT / "upstream", generated], check=True)
        count, total = write_check(generated)
        # The unified library supplies the same original theorem definitions to every bridge.
        extra = [generated, library / ".lake/build/lib/lean", inbox]
        lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=lsc, text=True).strip()
        env = {**os.environ, "ELAN_TOOLCHAIN": (lsc / "lean-toolchain").read_text().strip(),
               "LEAN_PATH": os.pathsep.join([*map(str, extra), lean_path])}
        def compile_module(mod):
            subprocess.run(["lean", "-j", "1", "-DwarningAsError=true", "--root=" + str(generated),
                            "-o", mod + ".olean", mod + ".lean"], cwd=generated, env=env, check=True)
        def compile_family(family):
            _, program, bridge = family
            for mod in (program + ".types", program + ".def", bridge):
                compile_module(mod)

        compile_module("PromptBridge")
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(compile_family, PROGRAMS))
        compile_module("CheckTransfers")
        print(f"Source-projection transfers checked: {count}/{total} distinct catalog declarations.")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
