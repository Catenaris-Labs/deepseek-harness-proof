import Smh
import Unit48
import Unit48.Rules
import Unit48.Observe
import Unit48.HandoffRules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit48.receiverChecks
  | [] => Smh.serveJudge Unit48.judge
  | ["--offers"] => Smh.serve Unit48.offers
  | ["--observe"] => Smh.serve Unit48.observe
  | ["judge-observe"] => Smh.serveSpec Unit48.HandoffRules.Spec
  | ["judge-offers"] => Smh.serveSpec Unit48.Rules.Spec
  | _ => throw (IO.userError "usage: unit48-judge [--offers]")
