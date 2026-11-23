import Smh
import Unit40
def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit40.judgeScreen
  | ["--screen"] => Smh.serve Unit40.screenStages
  | _ => throw (IO.userError "unknown mode")
