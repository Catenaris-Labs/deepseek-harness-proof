import Smh
import Unit5
import Unit5.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serve Unit5.semantics
  | ["judge"] => Smh.serveSpec Unit5.Rules.Spec
  | _ => throw (IO.userError "usage: unit5-semantics [judge]")
