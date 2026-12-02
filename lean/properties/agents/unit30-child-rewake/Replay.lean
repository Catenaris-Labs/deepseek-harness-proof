import Smh
import Unit30
import Unit30.Observe
import Unit30.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit30.judge
  | ["--predict"] => Smh.serve Unit30.predict
  | ["--wake-steps"] => Smh.serve Unit30.wakeSteps
  | ["--observe"] => Smh.serve Unit30.observe
  | ["--observe", "fixed"] => Smh.serve Unit30.observeFixed
  | ["judge-observe"] => Smh.serveSpec Unit30.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
