import Smh
import Unit10
import Unit10.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit10.browserStages
  | [] => Smh.serveJudge Unit10.judge
  | ["--steps"] => Smh.serve Unit10.traceSteps
  | ["judge-steps"] => Smh.serveSpec Unit10.Rules.Spec
  | _ => throw (IO.userError "usage: unit10-judge [--steps]")
