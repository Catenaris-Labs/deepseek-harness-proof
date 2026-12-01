import Smh
import Unit40
import Unit40.Rules
import Unit40.Observe
import Unit40.FollowRules

private structure RingInput where
  cap : Model.ByteCount
  chunks : List String
  cursor : Nat
  deriving Lean.FromJson

private structure Reading where
  earliest : Nat
  next : Nat
  lossy : Bool
  texts : List String
  deriving Lean.ToJson

/-- Whole chunks, fixed cap, cursor on a chunk boundary. The E2E uses a
    separate judge to check frame splitting, channels and browser feedback. -/
private def predict (i : RingInput) : Reading :=
  let (base, kept) := Unit40.trim i.cap 0 i.chunks
  ⟨base, base + (kept.map String.utf8ByteSize).sum, Unit40.lost i.cursor base,
    Unit40.readChunks i.cursor base kept⟩

def main (args : List String) : IO Unit :=
  match args with
  | [] => Smh.serveJudge Unit40.judge
  | ["--ring"] => Smh.serve predict
  | ["--follow"] => Smh.serve Unit40.followStages
  | ["--observe"] => Smh.serve Unit40.observe
  | ["judge-observe"] => Smh.serveSpec Unit40.FollowRules.Spec
  | ["judge-ring"] => Smh.serveSpec Unit40.Rules.Spec
  | _ => throw (IO.userError "usage: unit40-judge [--ring]")
