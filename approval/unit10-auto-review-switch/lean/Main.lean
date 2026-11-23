import Smh
import Unit10

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit10.browserStages
  | [] => Smh.serveJudge Unit10.judge
  | ["--steps"] => Smh.serve Unit10.traceSteps
  | _ => throw (IO.userError "usage: unit10-judge [--steps]")
