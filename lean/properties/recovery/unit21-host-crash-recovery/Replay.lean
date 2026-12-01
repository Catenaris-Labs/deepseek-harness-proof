import Smh
import Unit21
import Unit21.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit21.judge
  | ["--targets"] => Smh.serve Unit21.targetFrames
  | ["--restores"] => Smh.serve Unit21.restoredPrompts
  | ["--host-steps"] => Smh.serve Unit21.hostSteps
  | ["judge-restores"] => Smh.serveSpec Unit21.Rules.RestoreSpec
  | ["judge-targets"] => Smh.serveSpec Unit21.Rules.TargetSpec
  | _ => throw (IO.userError "unknown mode")
