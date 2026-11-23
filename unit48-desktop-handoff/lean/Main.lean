import Smh
import Unit48

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit48.receiverChecks
  | [] => Smh.serveJudge Unit48.judge
  | ["--offers"] => Smh.serve Unit48.offers
  | _ => throw (IO.userError "usage: unit48-judge [--offers]")
