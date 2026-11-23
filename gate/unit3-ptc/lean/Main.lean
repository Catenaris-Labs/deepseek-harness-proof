import Smh
import Unit3

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["strict"] => Smh.serve (Unit3.semantics .strict)
  | ["late"] => Smh.serve (Unit3.semantics .late)
  | _ => throw (IO.userError "usage: unit3-semantics [strict|late]")
