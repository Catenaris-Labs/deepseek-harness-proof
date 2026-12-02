import Smh
import Unit21
import Unit21.Rules
import Unit21.WebRules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit21.judge
  | ["--targets"] => Smh.serve Unit21.targetFrames
  | ["--targets", "fixed"] => Smh.serve (Unit21.targetFramesFor true)
  | ["--restores"] => Smh.serve Unit21.restoredPrompts
  | ["--restores", "fixed"] => Smh.serve (Unit21.restoredPromptsFor true)
  | ["--host-steps"] => Smh.serve Unit21.hostSteps
  | ["--observe"] => Smh.serve Unit21.observe
  | ["--observe", "fixed"] => Smh.serve (Unit21.observeFor true)
  | ["judge-observe"] => Smh.serveSpec Unit21.WebRules.Spec
  | ["judge-restores"] => Smh.serveSpec Unit21.Rules.RestoreSpec
  | ["judge-targets"] => Smh.serveSpec Unit21.Rules.TargetSpec
  | _ => throw (IO.userError "unknown mode")
