import Smh
import Unit50

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit50.judge
  | ["--predict"] => Smh.serve Unit50.predict
  | ["--hops"] => Smh.serve Unit50.hops
  | _ => throw (IO.userError "unknown mode")
