import Smh
import Unit39
import Unit39.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit39.judge
  | ["--physical"] => Smh.serve Unit39.physicalPrefix
  | ["--framing"] => Smh.serve Unit39.scanChunks
  | ["--lifecycle"] => Smh.serve Unit39.lifecycle
  | ["judge-framing"] => Smh.serveSpec Unit39.Rules.FramingSpec
  | ["judge-physical"] => Smh.serveSpec (Unit39.Rules.PhysicalSpec false)
  | ["judge-physical-strict"] => Smh.serveSpec (Unit39.Rules.PhysicalSpec true)
  | _ => throw (IO.userError "usage: unit39-judge [--framing]")
