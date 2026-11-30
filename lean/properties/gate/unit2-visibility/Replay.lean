import Smh
import Unit2
import Unit2.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["chain"] => Smh.serve (Unit2.semantics .chain)
  | ["own-exempt"] => Smh.serve (Unit2.semantics .ownExempt)
  | ["flat"] => Smh.serve (Unit2.semantics .flat)
  | ["judge-chain"] => Smh.serveSpec (fun i o => Unit2.Rules.accepts .chain i o = true)
  | ["judge-flat"] => Smh.serveSpec (fun i o => Unit2.Rules.accepts .flat i o = true)
  | ["judge-own-exempt"] => Smh.serveSpec (fun i o => Unit2.Rules.accepts .ownExempt i o = true)
  | ["precondition"] => Smh.servePrecondition Unit2.precondition
  | _ => throw (IO.userError "usage: unit2-semantics [chain|own-exempt|flat|precondition]")
