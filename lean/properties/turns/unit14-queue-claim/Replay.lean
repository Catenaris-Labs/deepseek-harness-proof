import Smh
import Unit14

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit14.judge
  | ["--claims"] => Smh.serve Unit14.claimSchedule
  | ["--web"] => Smh.serve Unit14.webSchedule
  | ["--changes"] => Smh.serve Unit14.queueTrace
  | _ => throw (IO.userError "usage: unit14-judge [--claims]")
