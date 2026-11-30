import Smh
import Side
import Side.Rules

def main (args : List String) : IO Unit := do
  match args with
  | ["semantics"] => Smh.serve Side.lookupReplay
  | [] | ["judge-documented"] => Smh.serveSpec (fun i o => Side.Rules.documented i o = true)
  | ["judge-prepared"] => Smh.serveSpec (fun i o => Side.Rules.retainPrepared i o = true)
  | _ => throw (IO.userError "expected judge-documented or judge-prepared")
