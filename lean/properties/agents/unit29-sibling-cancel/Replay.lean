import Smh
import Unit29
import Unit29.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit29.judge
  | ["--predict"] => Smh.serve Unit29.predict
  | ["--siblings"] => Smh.serve Unit29.siblingSteps
  | ["--lanes"] => Smh.serve Unit29.laneSteps
  | ["judge-siblings"] => Smh.serveSpec Unit29.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
