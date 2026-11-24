import Smh
import Unit33

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit33.judge
  | ["--cold-cards"] => Smh.serve Unit33.scriptedCards
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | _ => throw (IO.userError "usage: unit33-judge [--cold-cards]")
