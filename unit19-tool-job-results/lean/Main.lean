import Smh
import Unit19

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit19.webJobs
  | [] => Smh.serveJudge Unit19.judge
  | ["--predict"] => Smh.serve Unit19.predict
  | ["--jobs"] => Smh.serve Unit19.jobSteps
  | _ => throw (IO.userError "unknown mode")
