import Smh
import Unit19
import Unit19.Rules
import Unit19.Observe
import Unit19.ParallelRules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit19.webJobs
  | [] => Smh.serveJudge Unit19.judge
  | ["--predict"] => Smh.serve Unit19.predict
  | ["--jobs"] => Smh.serve Unit19.jobSteps
  | ["--observe"] => Smh.serve Unit19.observe
  | ["judge-observe"] => Smh.serveSpec Unit19.ParallelRules.Spec
  | ["judge-jobs"] => Smh.serveSpec Unit19.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
