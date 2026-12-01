import Smh
import Unit42
import Unit42.Rules
import Unit42.Observe
import Unit42.RetryRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit42.judge
  | ["--journal"] => Smh.serve Unit42.replayJournal
  | ["--rpc-steps"] => Smh.serve Unit42.rpcSteps
  | ["--observe"] => Smh.serve Unit42.observe
  | ["judge-observe"] => Smh.serveSpec Unit42.RetryRules.Spec
  | ["judge-journal"] => Smh.serveSpec Unit42.Rules.Spec
  | _ => throw (IO.userError "usage: unit42-judge [--journal]")
