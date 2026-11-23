import Smh
import Unit26

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit26.judge
  | ["--plan"] => Smh.serve Unit26.callPlan
  | ["--visits"] => Smh.serve Unit26.visitsFor
  | _ => throw (IO.userError "usage: unit26-judge [--plan]")
