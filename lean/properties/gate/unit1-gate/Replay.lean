import Smh
import Unit1

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["strict"] => Smh.serve (Unit1.semantics .strict)
  | ["late"] => Smh.serve (Unit1.semantics .late)
  | ["broken"] => Smh.serve Unit1.brokenSemantics
  | _ => throw (IO.userError "usage: unit1-semantics [strict|late]")
