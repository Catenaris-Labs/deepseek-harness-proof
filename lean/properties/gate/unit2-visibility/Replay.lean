import Smh
import Unit2

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["chain"] => Smh.serve (Unit2.semantics .chain)
  | ["own-exempt"] => Smh.serve (Unit2.semantics .ownExempt)
  | ["flat"] => Smh.serve (Unit2.semantics .flat)
  | ["precondition"] => Smh.servePrecondition Unit2.precondition
  | _ => throw (IO.userError "usage: unit2-semantics [chain|own-exempt|flat|precondition]")
