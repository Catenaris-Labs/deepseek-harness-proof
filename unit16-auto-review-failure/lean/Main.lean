import Smh
import Unit16

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit16.browserStages
  | [] => Smh.serveJudge Unit16.judge
  | ["--steps"] => Smh.serve Unit16.traceSteps
  | _ => throw (IO.userError "usage: unit16-judge [--steps]")
