import Smh
import Unit25
import Unit25.Rules
import Unit25.Observe
import Unit25.JobRules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit25.transferStages
  | ["--producer"] => Smh.serve Unit25.producer
  | ["--fixture"] => Smh.serveJudge Unit25.judgeFixture
  | [] => Smh.serveJudge Unit25.judge
  | ["--version"] => Smh.serve Unit25.followVersionOriginal
  | ["--version", "fixed"] => Smh.serve Unit25.followVersion
  | ["--job-visibility"] => Smh.serve Unit25.jobVisibility
  | ["--observe"] => Smh.serve Unit25.observe
  | ["judge-observe"] => Smh.serveSpec Unit25.JobRules.Spec
  | ["judge-version"] => Smh.serveSpec Unit25.Rules.Spec
  | ["judge-job-visibility"] => Smh.serveSpec Unit25.Rules.VisibilitySpec
  | _ => throw (IO.userError "usage: unit25-judge [--version]")
