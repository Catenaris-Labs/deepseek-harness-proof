import Smh
import Unit4

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit4.judge
  | ["--identity"] => Smh.serve Unit4.identityPlan
  | _ => throw (IO.userError "usage: unit4-judge [--identity]")
