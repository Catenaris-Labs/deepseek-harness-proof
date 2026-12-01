import Smh
import Unit37
import Unit37.Rules
import Unit37.Observe
import Unit37.HookRules

private def runJudge : IO Unit := Smh.serveJudge fun (mode : String) (trace : Unit37.HookIdentityTrace) =>
  if mode.startsWith "direct/" then Unit37.Attribution.directEvidence (mode.drop 7).toString trace
  else Unit37.judge mode trace

def main (args : List String) : IO Unit :=
  match args with
  | [] => runJudge
  | ["--ordinary"] => Smh.serve Unit37.unchangedStages
  | ["--observe"] => Smh.serve Unit37.observe
  | ["judge-observe"] => Smh.serveSpec Unit37.HookRules.Spec
  | ["judge-ordinary"] => Smh.serveSpec Unit37.Rules.Spec
  | _ => throw (IO.userError "unknown mode")
