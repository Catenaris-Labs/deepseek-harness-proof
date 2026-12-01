import Smh
import Unit16
import Unit16.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit16.browserStages
  | [] => Smh.serveJudge Unit16.judge
  | ["--steps"] => Smh.serve Unit16.traceSteps
  | ["judge-steps"] => Smh.serveSpec Unit16.Rules.Spec
  | _ => throw (IO.userError "usage: unit16-judge [--steps]")
