import Smh
import Unit38
import Unit38.Observe
import Unit38.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit38.judge
  | ["--predict"] => Smh.serve Unit38.predict
  | ["--steps"] => Smh.serve Unit38.historySteps
  | ["--observe"] => Smh.serve Unit38.observe
  | ["--observe", "fixed"] => Smh.serve (Unit38.observeVariant .fixed)
  | ["judge-observe"] => Smh.serveSpec Unit38.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
