import Smh
import Unit35

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit35.judge
  | ["--windows"] => Smh.serve (Unit35.windowSeries [])
  | ["--cold-cards"] => Smh.serve Unit34.scriptedCards
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["--browser-pages"] => Smh.serve Unit35.browserPages
  | _ => throw (IO.userError "usage: unit35-judge [--windows|--cold-cards]")
