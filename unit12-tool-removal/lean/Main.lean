import Smh
import Unit12

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit12.browserStages
  | [] => Smh.serveJudge Unit12.judge
  | ["--steps"] => Smh.serve Unit12.traceSteps
  | _ => throw (IO.userError "usage: unit12-judge [--steps]")
