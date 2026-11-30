import Smh
import Unit4
import Unit4.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["judge-frozen"] => Smh.serveSpec (fun i o => Unit4.Rules.accepts false i o = true)
  | ["judge-transform"] => Smh.serveSpec (fun i o => Unit4.Rules.accepts true i o = true)
  | ["--identity"] => Smh.serve Unit4.identityPlan
  | _ => throw (IO.userError "usage: unit4-judge [--identity]")
