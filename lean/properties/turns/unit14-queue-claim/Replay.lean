import Smh
import Unit14
import Unit14.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit14.judge
  | ["--claims"] => Smh.serve Unit14.claimSchedule
  | ["--web"] => Smh.serve Unit14.webSchedule
  | ["--changes"] => Smh.serve Unit14.queueTrace
  | ["judge-claims"] => Smh.serveSpec Unit14.Rules.ClaimSpec
  | ["judge-changes"] => Smh.serveSpec Unit14.Rules.ChangeSpec
  | _ => throw (IO.userError "usage: unit14-judge [--claims]")
