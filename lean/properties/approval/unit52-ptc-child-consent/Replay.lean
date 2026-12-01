import Smh
import Unit52
import Unit52.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit52.visibleControls
  | ["--replySteps"] => Smh.serve Unit52.replySteps
  | [] => Smh.serveJudge Unit52.judge
  | ["--predict"] => Smh.serve Unit52.predict
  | ["--journal-steps"] => Smh.serve Unit52.journalSteps
  | ["judge-replies"] => Smh.serveSpec Unit52.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
