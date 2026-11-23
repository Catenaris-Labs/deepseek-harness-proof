import Smh
import Unit9

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit9.judge
  | ["--steps"] => Smh.serve Unit9.traceSteps
  | ["--composer"] => Smh.serve Unit9.composer
  | _ => throw (IO.userError "usage: unit9-judge [--steps]")
