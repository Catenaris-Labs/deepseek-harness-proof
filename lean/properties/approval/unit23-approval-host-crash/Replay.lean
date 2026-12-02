import Smh
import Unit23
import Unit23.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit23.judge
  | ["--windows"] => Smh.serve Unit23.windowDecisions
  | ["--decisions"] => Smh.serve Unit23.recoveredDecisions
  | ["--decisions", "fixed"] => Smh.serve (Unit23.recoveredDecisionsFor true)
  | ["--host"] => Smh.serve Unit23.hostFrames
  | ["judge-windows"] => Smh.serveSpec Unit23.Rules.Spec
  | ["judge-decisions"] => Smh.serveSpec Unit23.Rules.RepairSpec
  | _ => throw (IO.userError "unknown mode")
