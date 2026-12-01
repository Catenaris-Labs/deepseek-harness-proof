import Smh
import Unit48
import Unit48.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit48.receiverChecks
  | [] => Smh.serveJudge Unit48.judge
  | ["--offers"] => Smh.serve Unit48.offers
  | ["judge-offers"] => Smh.serveSpec Unit48.Rules.Spec
  | _ => throw (IO.userError "usage: unit48-judge [--offers]")
