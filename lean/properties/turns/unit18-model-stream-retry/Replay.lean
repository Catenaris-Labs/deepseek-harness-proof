import Smh
import Unit18
import Unit18.Rules
import Unit18.Observe
import Unit18.StreamRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit18.judge
  | ["--steps"] => Smh.serve Unit18.traceSteps
  | ["--retry"] => Smh.serve Unit18.retrySteps
  | ["judge-retry"] => Smh.serveSpec (Unit18.Rules.Spec true)
  | ["--observe"] => Smh.serve Unit18.observe
  | ["judge-observe"] => Smh.serveSpec Unit18.StreamRules.Spec
  | ["judge-retry-per-turn"] => Smh.serveSpec (Unit18.Rules.Spec false)
  | _ => throw (IO.userError "usage: unit18-judge [--steps|--retry|--observe]")
