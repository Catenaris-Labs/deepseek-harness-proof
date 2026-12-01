import Smh
import Unit47
import Unit47.Rules
import Unit47.Observe
import Unit47.HelperRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit47.judge
  | ["--artifact"] => Smh.serve Unit47.expectedArtifact
  | ["--transfer"] => Smh.serve Unit47.browserTransfer
  | ["--observe"] => Smh.serve Unit47.observe
  | ["judge-observe"] => Smh.serveSpec Unit47.HelperRules.Spec
  | ["judge-artifact"] => Smh.serveSpec Unit47.Rules.Spec
  | _ => throw (IO.userError "usage: unit47-judge [--artifact]")
