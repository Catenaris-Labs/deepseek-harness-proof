import Smh
import Unit20

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit20.cutStages
  | ["--other"] => Smh.serve Unit20.otherSession
  | [] => Smh.serveJudge Unit20.judge
  | ["--predict"] => Smh.serve Unit20.predict
  | ["--journal"] => Smh.serve Unit20.durableSteps
  | ["--frames"] => Smh.serve Unit20.frameOutputs
  | _ => throw (IO.userError "unknown mode")
