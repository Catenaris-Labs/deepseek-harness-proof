import Smh
import Unit32

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit32.judge
  | ["--cards"] => Smh.serve Unit32.predictedCards
  | ["--restart"] => Smh.serve Unit32.restartSteps
  | _ => throw (IO.userError "unknown mode")
