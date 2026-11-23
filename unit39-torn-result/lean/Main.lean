import Smh
import Unit39

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit39.judge
  | ["--physical"] => Smh.serve Unit39.physicalPrefix
  | ["--framing"] => Smh.serve Unit39.scanChunks
  | ["--lifecycle"] => Smh.serve Unit39.lifecycle
  | _ => throw (IO.userError "usage: unit39-judge [--framing]")
