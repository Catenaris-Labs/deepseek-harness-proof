import Smh
import Unit30

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit30.judge
  | ["--predict"] => Smh.serve Unit30.predict
  | ["--wake-steps"] => Smh.serve Unit30.wakeSteps
  | _ => throw (IO.userError "unknown mode")
