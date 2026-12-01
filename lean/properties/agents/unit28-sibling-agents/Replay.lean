import Smh
import Unit28
import Unit28.Rules
import Unit28.Observe
import Unit28.SiblingRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit28.judge
  | ["--predict"] => Smh.serve Unit28.predict
  | ["--notices"] => Smh.serve Unit28.noticesAfter
  | ["--lanes"] => Smh.serve Unit28.laneSteps
  | ["--observe"] => Smh.serve Unit28.observe
  | ["judge-observe"] => Smh.serveSpec Unit28.SiblingRules.Spec
  | ["judge-notices"] => Smh.serveSpec Unit28.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
