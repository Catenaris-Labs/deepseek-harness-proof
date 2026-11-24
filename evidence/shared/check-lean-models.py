"""Build all unit models and check the transitive axioms of their theorem constants."""
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]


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
                   cwd=ROOT / "lean/model", check=True)
    print("Identifier domains: 30 cross-domain and 6 implicit String assignments rejected", flush=True)


def check_unit(project, module, lake):
    subprocess.run([lake, "build"], cwd=project, check=True)
    # Ask Lean about compiled declarations, including generated equation lemmas
    # and nested namespaces. A textual search for "sorry" misses dependencies.
    audit = f"""import {module}
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open Lean Elab Command Meta
run_cmd
  let mut checked : Nat := 0
  let mut contracts : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    if !Name.isPrefixOf `{module} name then continue
    if info.type.getForallBody.getAppFn.constName? == some `Smh.FnRefinement then
      contracts := contracts + 1
      liftTermElabM do
        let c ← mkConstWithFreshMVarLevels name
        forallTelescopeReducing (← inferType c) fun xs _ => do
          let agrees ← mkAppM `Smh.FnRefinement.agrees #[mkAppN c xs]
          forallTelescopeReducing (← inferType agrees) fun _ equation => do
            let some (_, lhs, rhs) := equation.eq? | throwError "expected equality in {{name}}"
            if ← withTransparency .all (isDefEq lhs rhs) then
              throwError "definitionally identical function contract {{name}}"
    if info.isTheorem then
      let axioms ← collectAxioms name
      for ax in axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {{ax}} in {{name}}"
      checked := checked + 1
  if contracts > 0 then logInfo m!"{module}: checked {{contracts}} function contracts for definitional equality"
  if checked == 0 then throwError "no theorem constants in {module}"
  logInfo m!"{module}: checked {{checked}} theorem constants"
"""
    subprocess.run([lake, "env", "lean", "--stdin"], input=audit, text=True,
                   cwd=project, check=True)


if __name__ == "__main__":
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    check_unit(ROOT / "lean/model", "Model", lake)
    check_identifier_domains(lake)
    for n in range(1, 53):
        (project,) = ROOT.glob(f"lean/properties/*/unit{n}-*")
        check_unit(project, f"Unit{n}", lake)
    check_unit(ROOT / "lean/properties/gate/side-lookup", "Side", lake)
