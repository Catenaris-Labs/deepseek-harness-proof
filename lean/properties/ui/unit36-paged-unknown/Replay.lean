import Smh
import Unit36

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit36.judge
  | ["--cold-cards"] => Smh.serve Unit34.scriptedCards
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["--browser-pages"] => Smh.serve Unit35.browserPages
  | _ => throw (IO.userError "usage: unit36-judge [--cold-cards]")
