import Smh
import Unit1
import Unit1.GateRules
import Unit1.LookupSpec

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["strict"] => Smh.serve (Unit1.semantics .strict)
  | ["late"] => Smh.serve (Unit1.semantics .late)
  | ["judge-rules"] => Smh.serveSpec Unit1.GateRules.Spec
  | ["judge-q1-early"] => Smh.serveSpec Unit1.LookupSpec.early
  | ["judge-q1-late"] => Smh.serveSpec Unit1.LookupSpec.late
  | ["judge-q2-denial"] => Smh.serveSpec (fun i o => Unit1.GateRules.q2 true i o = true)
  | ["judge-q2-cancel"] => Smh.serveSpec (fun i o => Unit1.GateRules.q2 false i o = true)
  | ["broken"] => Smh.serve Unit1.brokenSemantics
  | _ => throw (IO.userError "usage: unit1-semantics [strict|late|broken|judge-q1-early|judge-q1-late]")
