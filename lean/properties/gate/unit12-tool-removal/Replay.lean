import Smh
import Unit12
import Unit12.Rules
import Unit12.Observe
import Unit12.WebRules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit12.browserStages
  | [] => Smh.serveJudge Unit12.judge
  | ["--steps"] => Smh.serve Unit12.traceSteps
  | ["--observe"] => Smh.serve Unit12.observeRun
  | ["judge-observe"] => Smh.serveSpec Unit12.WebRules.Spec
  | ["judge-steps"] => Smh.serveSpec Unit12.Rules.Spec
  | _ => throw (IO.userError "usage: unit12-judge [--steps]")
