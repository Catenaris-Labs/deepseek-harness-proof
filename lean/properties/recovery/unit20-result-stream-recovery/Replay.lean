import Smh
import Unit20
import Unit20.Rules

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit20.cutStages
  | ["--other"] => Smh.serve Unit20.otherSession
  | [] => Smh.serveJudge Unit20.judge
  | ["--predict"] => Smh.serve Unit20.predict
  | ["--journal"] => Smh.serve Unit20.durableSteps
  | ["--frames"] => Smh.serve Unit20.frameOutputs
  | ["judge-journal"] => Smh.serveSpec Unit20.Rules.JournalSpec
  | ["judge-frames"] => Smh.serveSpec Unit20.Rules.FramesSpec
  | _ => throw (IO.userError "unknown mode")
