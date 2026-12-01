import Smh
import Unit50
import Unit50.Observe
import Unit50.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit50.judge
  | ["--predict"] => Smh.serve Unit50.predict
  | ["--hops"] => Smh.serve Unit50.hops
  | ["--observe"] => Smh.serve Unit50.observe
  | ["judge-observe"] => Smh.serveSpec Unit50.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
