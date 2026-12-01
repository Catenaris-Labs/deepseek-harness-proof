import Smh
import Unit11
import Unit11.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit11.browserStages
  | [] => Smh.serveJudge Unit11.judge
  | ["--steps"] => Smh.serve Unit11.traceSteps
  | ["judge-steps"] => Smh.serveSpec Unit11.Rules.Spec
  | _ => throw (IO.userError "usage: unit11-judge [--steps]")
