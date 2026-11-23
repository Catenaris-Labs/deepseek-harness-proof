import Smh
import Unit17

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit17.judge
  | ["--steps"] => Smh.serve Unit17.traceSteps
  | ["--pipeline"] => Smh.serve Unit17.pipelineSteps
  | _ => throw (IO.userError "usage: unit17-judge [--steps|--pipeline]")
