"""Compile every registered Lean result using LemmaScript's pinned Lean.

The temporary Lake project uses the repository sources, including certificate
templates. Checking these declarations establishes compatibility, not a TS bridge.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def prepare(work):
    catalog = json.loads((ROOT / "spec/properties.json").read_text())
    names = sorted({n for row in catalog for field in ("theorems", "counterexamples")
                    for n in row.get(field, [])})
    modules = {}
    for package in [ROOT / "lean/smh", ROOT / "lean/model",
                    *sorted((ROOT / "lean/properties").glob("*/*"))]:
        for module in package.glob("*.lean"):
            if (module.parent / module.stem).is_dir():
                modules[module.stem] = module
    for source in (ROOT / "evidence/shared/certificates").glob("*.lean"):
        modules["Registered" + source.stem] = source
    for name, source in modules.items():
        shutil.copyfile(source, work / (name + ".lean"))
        if source.with_suffix("").is_dir():
            shutil.copytree(source.with_suffix(""), work / name)
    # Two tactic scripts differ between Lean 4.36 and lsc's Lean 4.34.
    subprocess.run(["patch", "-f", "-F", "0", "-p1", "-i",
                    str(Path(__file__).with_name("lean-4.34-unit9.patch"))], cwd=work, check=True)
    imports = "\n".join("import " + mod for mod in sorted(modules))
    checks = '\n'.join("  checkRegistered `" + name for name in names)
    source = f"""{imports}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command

private def checkRegistered (decl : Name) : CommandElabM Unit := do
  let some info := (← getEnv).find? decl | throwError "missing {{decl}}"
  unless info.isTheorem do throwError "expected theorem {{decl}}"
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}} in {{decl}}"

run_cmd
{checks}
"""
    (work / "CatalogAudit.lean").write_text(source)
    (work / "lakefile.toml").write_text('name = "catalog"\n' + ''.join(
        f'\n[[lean_lib]]\nname = "{n}"\n' for n in [*modules, "CatalogAudit"]))
    return len(catalog), len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep-build", type=Path, help="retain an initially empty build directory")
    args = parser.parse_args()
    lsc = Path(os.environ["LSC_ROOT"]).resolve()
    with tempfile.TemporaryDirectory() as scratch:
        work = args.keep_build or Path(scratch)
        work.mkdir(parents=True, exist_ok=True)
        if any(work.iterdir()):
            parser.error("build directory must be empty")
        count, names = prepare(work)
        toolchain = (lsc / "lean-toolchain").read_text().strip()
        (work / "lean-toolchain").write_text(toolchain + "\n")
        subprocess.run(["lake", "build", "CatalogAudit"], cwd=work, check=True,
                       env={**os.environ, "ELAN_TOOLCHAIN": toolchain})
        print(f"{count} registered properties, {names} distinct theorem declarations checked ({toolchain}).")


if __name__ == "__main__":
    main()
