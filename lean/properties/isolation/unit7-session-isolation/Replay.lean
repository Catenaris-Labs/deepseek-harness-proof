import Smh
import Unit7
import Unit7.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serve Unit7.semantics
  | ["judge"] => Smh.serveSpec Unit7.Rules.Spec
  | _ => throw (IO.userError "usage: unit7-semantics [judge]")
