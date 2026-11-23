import Smh
import Unit43

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit43.judge
  | ["--predict"] => Smh.serve Unit43.predict
  | ["--steps"] => Smh.serve Unit43.trace
  | _ => throw (IO.userError "unknown mode")
