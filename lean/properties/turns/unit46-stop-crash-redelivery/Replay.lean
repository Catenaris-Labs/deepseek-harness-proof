import Smh
import Unit46
import Unit46.Observe
import Unit46.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit46.judge
  | ["--predict"] => Smh.serve Unit46.predict
  | ["--steps"] => Smh.serve Unit46.checkpoints
  | ["--observe"] => Smh.serve Unit46.observe
  | ["judge-observe"] => Smh.serveSpec Unit46.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
