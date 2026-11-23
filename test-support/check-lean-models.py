"""Build all unit models and check the transitive axioms of their theorem constants."""
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def check_identifier_domains(lake):
    domains = ("SessionId", "ToolCallId", "ApprovalId", "JobId", "PromptRequestId", "MessageId")
    checks = ["import Model", "open Model", "set_option autoImplicit false"]
    for source in domains:
        checks.append(f"example (x : {source}) : {source} := by")
        for target in domains:
            if source != target:
                checks.append(f"  fail_if_success let _ : {target} := x")
        checks.append("  exact x")
    checks.append("example (raw : String) : String := by")
    checks.extend(f"  fail_if_success let _ : {target} := raw" for target in domains)
    checks.append("  exact raw")
    subprocess.run([lake, "env", "lean", "--stdin"], input="\n".join(checks), text=True,
                   cwd=ROOT / "model", check=True)
    print("Identifier domains: 30 cross-domain and 6 implicit String assignments rejected", flush=True)


def check_unit(project, module, lake):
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
    check_unit(ROOT / "model", "Model", lake)
    check_identifier_domains(lake)
    for n in range(1, 53):
        (project,) = ROOT.glob(f"*/unit{n}-*/lean")
        check_unit(project, f"Unit{n}", lake)
    check_unit(ROOT / "gate/side-lookup/lean", "Side", lake)
