import Smh
import Unit20
import Unit20.Rules
import Unit20.Observe
import Unit20.WebRules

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
  | ["--observe"] => Smh.serve Unit20.observe
  | ["judge-observe"] => Smh.serveSpec Unit20.WebRules.Spec
  | ["judge-frames-strict"] => Smh.serveSpec Unit20.Rules.FramesStrictSpec
  | _ => throw (IO.userError "unknown mode")
