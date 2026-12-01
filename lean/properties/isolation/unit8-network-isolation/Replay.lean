import Smh
import Unit8
import Unit8.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serve Unit8.semantics
  | ["judge"] => Smh.serveSpec Unit8.Rules.Spec
  | _ => throw (IO.userError "usage: unit8-semantics [judge]")
