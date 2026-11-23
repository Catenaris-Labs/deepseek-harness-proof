import Smh
import Unit18

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit18.judge
  | ["--steps"] => Smh.serve Unit18.traceSteps
  | ["--retry"] => Smh.serve Unit18.retrySteps
  | _ => throw (IO.userError "usage: unit18-judge [--steps|--retry]")
