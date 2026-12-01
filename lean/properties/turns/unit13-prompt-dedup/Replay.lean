import Smh
import Unit13
import Unit13.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--concurrent-web"] => Smh.serve Unit13.concurrentWeb
  | [] => Smh.serveJudge Unit13.judge
  | ["--steps"] => Smh.serve Unit13.traceSteps
  | ["--browser-steps"] => Smh.serve Unit13.browserSteps
  | ["judge-admission"] => Smh.serveSpec (Unit13.Rules.Spec false)
  | ["judge-admission-strict"] => Smh.serveSpec (Unit13.Rules.Spec true)
  | _ => throw (IO.userError "usage: unit13-judge [--steps|--browser-steps]")
