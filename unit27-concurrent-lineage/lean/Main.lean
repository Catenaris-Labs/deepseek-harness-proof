import Smh
import Unit27

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit27.judge
  | ["--predict"] => Smh.serve Unit27.predict
  | ["--lanes"] => Smh.serve Unit27.laneSteps
  | _ => throw (IO.userError "unknown mode")
