import Smh
import Unit36
import Unit36.Observe
import Unit36.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit36.judge
  | ["--cold-cards"] => Smh.serve Unit34.originalCards
  | ["--cold-cards", "fixed"] => Smh.serve Unit34.scriptedCards
  | ["--restart-steps"] => Smh.serve Unit31.recoverySteps
  | ["--browser-pages"] => Smh.serveExcept Unit35.Original.browserPages
  | ["--browser-pages", "fixed"] => Smh.serve Unit35.browserPages
  | ["--observe"] => Smh.serve (Unit36.observe .original)
  | ["--observe", "fixed"] => Smh.serve (Unit36.observe .fixed)
  | ["judge-observe"] => Smh.serveSpec Unit36.Rules.Spec
  | _ => throw (IO.userError "usage: unit36-judge [--cold-cards]")
