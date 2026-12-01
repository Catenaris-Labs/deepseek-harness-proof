import Smh
import Unit27
import Unit27.Observe
import Unit27.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit27.judge
  | ["--predict"] => Smh.serve Unit27.predict
  | ["--lanes"] => Smh.serve Unit27.laneSteps
  | ["--observe"] => Smh.serve Unit27.observe
  | ["judge-observe"] => Smh.serveSpec Unit27.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
