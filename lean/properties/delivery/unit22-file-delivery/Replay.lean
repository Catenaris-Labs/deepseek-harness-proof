import Smh
import Unit22
import Unit22.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit22.changeStages
  | [] => Smh.serveJudge Unit22.judge
  | ["--read"] => Smh.serve Unit22.predictRead
  | ["--present"] => Smh.serve Unit22.presentPrediction
  | ["--cards"] => Smh.serve Unit22.deliveryCards
  | ["judge-read"] => Smh.serveSpec Unit22.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
