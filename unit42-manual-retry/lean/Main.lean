import Smh
import Unit42

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit42.judge
  | ["--journal"] => Smh.serve Unit42.replayJournal
  | ["--rpc-steps"] => Smh.serve Unit42.rpcSteps
  | _ => throw (IO.userError "usage: unit42-judge [--journal]")
