import Smh
import Unit35
import Unit35.Rules
import Unit35.Original

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit35.judge
  | ["--windows"] => Smh.serveExcept (Unit35.Original.windowSeries [])
  | ["--windows", "fixed"] => Smh.serve (Unit35.windowSeries [])
  | ["--cold-cards"] => Smh.serve Unit34.originalCards
  | ["--cold-cards", "fixed"] => Smh.serve Unit34.scriptedCards
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["--browser-pages"] => Smh.serveExcept Unit35.Original.browserPages
  | ["--browser-pages", "fixed"] => Smh.serve Unit35.browserPages
  | ["judge-windows"] => Smh.serveSpec Unit35.Rules.Spec
  | _ => throw (IO.userError "usage: unit35-judge [--windows|--cold-cards]")
