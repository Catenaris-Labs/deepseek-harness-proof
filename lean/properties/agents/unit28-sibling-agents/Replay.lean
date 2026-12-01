import Smh
import Unit28
import Unit28.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit28.judge
  | ["--predict"] => Smh.serve Unit28.predict
  | ["--notices"] => Smh.serve Unit28.noticesAfter
  | ["--lanes"] => Smh.serve Unit28.laneSteps
  | ["judge-notices"] => Smh.serveSpec Unit28.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
