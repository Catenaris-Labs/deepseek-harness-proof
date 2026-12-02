import Smh
import Unit32
import Unit32.Observe
import Unit32.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit32.judge
  | ["--cards"] => Smh.serve Unit32.predictedCards
  | ["--restart"] => Smh.serve Unit32.restartSteps
  | ["--observe"] => Smh.serve Unit32.observe
  | ["--observe", "fixed"] => Smh.serve Unit32.observeFixed
  | ["judge-observe"] => Smh.serveSpec Unit32.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
