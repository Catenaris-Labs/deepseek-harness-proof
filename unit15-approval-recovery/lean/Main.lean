import Smh
import Unit15

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit15.judge
  | ["--steps"] => Smh.serve Unit15.traceSteps
  | ["--windows"] => Smh.serve Unit15.windowSnapshots
  | _ => throw (IO.userError "usage: unit15-judge [--steps]")
