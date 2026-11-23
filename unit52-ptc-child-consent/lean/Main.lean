import Smh
import Unit52

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit52.visibleControls
  | ["--replySteps"] => Smh.serve Unit52.replySteps
  | [] => Smh.serveJudge Unit52.judge
  | ["--predict"] => Smh.serve Unit52.predict
  | ["--journal-steps"] => Smh.serve Unit52.journalSteps
  | _ => throw (IO.userError "unknown mode")
