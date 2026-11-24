import Smh
import Unit46

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit46.judge
  | ["--predict"] => Smh.serve Unit46.predict
  | ["--steps"] => Smh.serve Unit46.checkpoints
  | _ => throw (IO.userError "unknown mode")
