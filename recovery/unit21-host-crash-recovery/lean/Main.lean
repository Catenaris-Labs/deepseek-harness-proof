import Smh
import Unit21

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit21.judge
  | ["--targets"] => Smh.serve Unit21.targetFrames
  | ["--restores"] => Smh.serve Unit21.restoredPrompts
  | ["--host-steps"] => Smh.serve Unit21.hostSteps
  | _ => throw (IO.userError "unknown mode")
