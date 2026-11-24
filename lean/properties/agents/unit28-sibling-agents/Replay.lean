import Smh
import Unit28

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit28.judge
  | ["--predict"] => Smh.serve Unit28.predict
  | ["--notices"] => Smh.serve Unit28.noticesAfter
  | ["--lanes"] => Smh.serve Unit28.laneSteps
  | _ => throw (IO.userError "unknown mode")
