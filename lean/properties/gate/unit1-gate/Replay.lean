import Smh
import Unit1
import Unit1.LookupSpec

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["strict"] => Smh.serve (Unit1.semantics .strict)
  | ["late"] => Smh.serve (Unit1.semantics .late)
  | ["judge-q1-early"] => Smh.serveSpec Unit1.LookupSpec.early
  | ["judge-q1-late"] => Smh.serveSpec Unit1.LookupSpec.late
  | ["broken"] => Smh.serve Unit1.brokenSemantics
  | _ => throw (IO.userError "usage: unit1-semantics [strict|late|broken|judge-q1-early|judge-q1-late]")
