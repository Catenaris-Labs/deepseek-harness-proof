import Smh
import Unit33
import Unit33.Observe
import Unit33.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit33.judge
  | ["--cold-cards"] => Smh.serve Unit33.scriptedCards
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["--observe"] => Smh.serve Unit33.observe
  | ["judge-observe"] => Smh.serveSpec Unit33.Rules.Spec
  | _ => throw (IO.userError "usage: unit33-judge [--cold-cards]")
