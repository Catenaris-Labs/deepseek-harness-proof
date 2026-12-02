import Smh
import Unit34
import Unit34.Rules
import Unit34.Observe
import Unit34.StepRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit34.judge
  | ["--cold-cards"] => Smh.serve Unit34.originalCards
  | ["--cold-cards", "fixed"] => Smh.serve Unit34.scriptedCards
  | ["--fork"] => Smh.serve Unit34.forkView
  | ["--fork", "fixed"] => Smh.serve (Unit34.forkViewOf true)
  | ["--repair"] => Smh.serve Unit34.repairedRows
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["--observe"] => Smh.serve Unit34.observe
  | ["--observe", "fixed"] => Smh.serve Unit34.observeFixed
  | ["judge-observe"] => Smh.serveSpec Unit34.StepRules.Spec
  | ["judge-fork"] => Smh.serveSpec Unit34.Rules.Spec
  | _ => throw (IO.userError "usage: unit34-judge [--cold-cards]")
