import Smh
import Unit34
import Unit34.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit34.judge
  | ["--cold-cards"] => Smh.serve Unit34.scriptedCards
  | ["--fork"] => Smh.serve Unit34.forkView
  | ["--repair"] => Smh.serve Unit34.repairedRows
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["judge-fork"] => Smh.serveSpec Unit34.Rules.Spec
  | _ => throw (IO.userError "usage: unit34-judge [--cold-cards]")
