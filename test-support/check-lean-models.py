"""Build units 9–52 and check the transitive axioms of their theorem constants."""
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def check_unit(number, lake):
    module = f"Unit{number}"
    (project,) = ROOT.glob(f"*/unit{number}-*/lean")
    subprocess.run([lake, "build"], cwd=project, check=True)
    # Ask Lean about compiled declarations, including generated equation lemmas
    # and nested namespaces. A textual search for "sorry" misses dependencies.
    audit = f"""import {module}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command
run_cmd
  let mut checked : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    if Name.isPrefixOf `{module} name && info.isTheorem then
      let axioms ← collectAxioms name
      for ax in axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {{ax}} in {{name}}"
      checked := checked + 1
  if checked == 0 then throwError "no theorem constants in {module}"
  logInfo m!"{module}: checked {{checked}} theorem constants"
"""
    subprocess.run([lake, "env", "lean", "--stdin"], input=audit, text=True,
                   cwd=project, check=True)


if __name__ == "__main__":
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    for n in range(9, 53):
        check_unit(n, lake)
