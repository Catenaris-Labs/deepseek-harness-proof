import Smh
import Unit43
import Unit43.Observe
import Unit43.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit43.judge
  | ["--predict"] => Smh.serve Unit43.predict
  | ["--steps"] => Smh.serve Unit43.trace
  | ["--observe"] => Smh.serve Unit43.observe
  | ["judge-observe"] => Smh.serveSpec Unit43.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
