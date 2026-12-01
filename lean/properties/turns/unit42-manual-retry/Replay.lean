import Smh
import Unit42
import Unit42.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit42.judge
  | ["--journal"] => Smh.serve Unit42.replayJournal
  | ["--rpc-steps"] => Smh.serve Unit42.rpcSteps
  | ["judge-journal"] => Smh.serveSpec Unit42.Rules.Spec
  | _ => throw (IO.userError "usage: unit42-judge [--journal]")
