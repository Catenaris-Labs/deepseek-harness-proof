import Smh
import Unit29

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit29.judge
  | ["--predict"] => Smh.serve Unit29.predict
  | ["--siblings"] => Smh.serve Unit29.siblingSteps
  | ["--lanes"] => Smh.serve Unit29.laneSteps
  | _ => throw (IO.userError "unknown mode")
