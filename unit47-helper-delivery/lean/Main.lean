import Smh
import Unit47

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit47.judge
  | ["--artifact"] => Smh.serve Unit47.expectedArtifact
  | ["--transfer"] => Smh.serve Unit47.browserTransfer
  | _ => throw (IO.userError "usage: unit47-judge [--artifact]")
