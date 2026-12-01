import Smh
import Unit6
import Unit6.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serve Unit6.semantics
  | ["judge"] => Smh.serveSpec Unit6.Rules.Spec
  | _ => throw (IO.userError "usage: unit6-semantics [judge]")
