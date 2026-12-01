import Smh
import Unit51
import Unit51.Observe
import Unit51.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit51.judge
  | ["--predict"] => Smh.serve Unit51.predict
  | ["--bindings"] => Smh.serve Unit51.bindingSteps
  | ["--observe"] => Smh.serve Unit51.observe
  | ["judge-observe"] => Smh.serveSpec Unit51.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
