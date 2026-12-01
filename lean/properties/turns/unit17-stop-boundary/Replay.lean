import Smh
import Unit17
import Unit17.Rules
import Unit17.Observe
import Unit17.StopRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit17.judge
  | ["--steps"] => Smh.serve Unit17.traceSteps
  | ["--pipeline"] => Smh.serve Unit17.pipelineSteps
  | ["judge-pipeline"] => Smh.serveSpec Unit17.Rules.Spec
  | ["--observe"] => Smh.serve Unit17.observe
  | ["judge-observe"] => Smh.serveSpec Unit17.StopRules.Spec
  | _ => throw (IO.userError "usage: unit17-judge [--steps|--pipeline|--observe]")
