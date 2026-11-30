import Smh
import Unit3
import Unit3.Rules

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["strict"] => Smh.serve (Unit3.semantics .strict)
  | ["judge-late"] => Smh.serveSpec (fun i o => Unit3.Rules.accepts false i o = true)
  | ["judge-early"] => Smh.serveSpec (fun i o => Unit3.Rules.accepts true i o = true)
  | ["late"] => Smh.serve (Unit3.semantics .late)
  | _ => throw (IO.userError "usage: unit3-semantics [strict|late]")
