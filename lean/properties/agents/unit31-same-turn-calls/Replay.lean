import Smh
import Unit31
import Unit31.Rules
import Unit31.Observe
import Unit31.BatchRules

private structure ReaderInput where
  ids : List Model.ToolCallId
  order : List Model.ToolCallId
  deriving Lean.FromJson

def main (args : List String) : IO Unit :=
  if args = ["--rejection"] then Smh.serveJudge Unit31.judgeRejection
  else if args = ["--batch-steps"] then Smh.serve Unit31.rejectedBatchSteps
  else if args = ["--readable"] then Smh.serve (fun (i : ReaderInput) =>
    Unit31.replayable [] (i.ids.map Unit31.advertiseId ++ i.order.map Unit31.settleId))
  else if args = ["--observe"] then Smh.serve Unit31.observe
  else if args = ["--observe", "fixed"] then Smh.serve (Unit31.observeVariant .fixed)
  else if args = ["judge-observe"] then Smh.serveSpec Unit31.BatchRules.Spec
  else if args = ["judge-readable"] then Smh.serveSpec Unit31.Rules.Spec
  else Smh.serveJudge Unit31.judge
