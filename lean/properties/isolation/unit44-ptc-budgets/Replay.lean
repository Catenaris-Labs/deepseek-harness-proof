import Smh
import Unit44
import Unit44.Rules
import Unit44.Observe
import Unit44.RuntimeRules

private structure LedgerInput where
  cap : Model.ByteCount
  text : String
  diagnostic : Option String
  deriving Lean.FromJson

/-- Single text entry, successful absent completion or a terminal diagnostic. -/
private def predict (input : LedgerInput) : String :=
  let charge := input.diagnostic.map (Unit44.diagnosticCharge input.cap)
  Unit44.budgetedText input.cap (charge.getD 0) input.text

def main (args : List String) : IO Unit :=
  match args with
  | ["--web-stages"] => Smh.serve Unit44.callbackStages
  | ["--entries"] => Smh.serve Unit44.ledgerStages
  | [] => Smh.serveJudge Unit44.judge
  | ["--configured"] => Smh.serveJudge Unit44.judgeConfigured
  | ["--ledger"] => Smh.serve predict
  | ["--observe"] => Smh.serve Unit44.observe
  | ["judge-observe"] => Smh.serveSpec Unit44.RuntimeRules.Spec
  | ["judge-entries"] => Smh.serveSpec Unit44.Rules.Spec
  | _ => throw (IO.userError "usage: unit44-judge [--ledger|--configured]")
