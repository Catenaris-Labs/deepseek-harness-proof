import Smh
import Unit23

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit23.judge
  | ["--windows"] => Smh.serve Unit23.windowDecisions
  | ["--decisions"] => Smh.serve Unit23.recoveredDecisions
  | ["--host"] => Smh.serve Unit23.hostFrames
  | _ => throw (IO.userError "unknown mode")
