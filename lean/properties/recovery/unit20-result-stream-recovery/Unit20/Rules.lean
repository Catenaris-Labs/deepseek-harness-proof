import Lean.Data.Json

/-! Independent judges for `spec/recovery/unit20-result-stream-recovery.md`. They read
the raw inputs and observations and do not use the semantic model.

`journal` (R1 R4): session A's follow window over persisted records `0, 1, …`, with
session B's records interleaved and a page read answering a discovered gap.
`frames` (R2 R5): the client fold of one live Assistant attempt. Its publication
decisions are documented only for when transient rows retire, so this judge checks
that and leaves the other decisions unconstrained. Whether a successful attempt must
retire its rows by the end of its step is open (Q20a); `FramesStrictSpec` is that
reading. -/

open Lean

namespace Unit20.Rules

/-! ### Journal -/

structure JournalOp where
  channel : String
  seq : Nat
  deriving FromJson

structure JournalInput where
  ops : List JournalOp
  deriving FromJson

structure JournalCheckpoint where
  entries : List Nat
  repairs : List Nat
  deriving FromJson

structure JournalAnswer where
  steps : List JournalCheckpoint
  deriving FromJson

structure Window where
  entries : List Nat := []
  repairs : Nat := 0
  repairing : Bool := false

/-- R1: records join in order without repeats; a gap asks for one page read, which
restores the contiguous prefix. R4: B's records never enter A's window. -/
def journalNext (w : Window) (op : JournalOp) : Window :=
  if op.channel == "b" then w
  else if op.channel == "repair" then { w with entries := List.range (op.seq + 1), repairing := false }
  else if w.repairing || op.seq < w.entries.length then w
  else if op.seq == w.entries.length then { w with entries := w.entries ++ [op.seq] }
  else { w with repairs := w.repairs + 1, repairing := true }

def journalRun (w : Window) : List JournalOp → List JournalCheckpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs =>
      let w' := journalNext w op
      c.entries == w'.entries && c.repairs.length == w'.repairs && journalRun w' ops cs
  | _, _ => false

def JournalSpec (i : JournalInput) (o : JournalAnswer) : Prop := journalRun {} i.ops o.steps = true

instance (i : JournalInput) (o : JournalAnswer) : Decidable (JournalSpec i o) := by
  unfold JournalSpec; infer_instance

/-! ### Frames -/

structure Ending where
  ending : String
  deriving FromJson

/-- An operation is a string (`switchAway`, `closeStep`) or a one-key object. -/
structure FrameOp where
  name : String
  ending : Option String

instance : FromJson FrameOp where
  fromJson? j := match j with
    | .str s => pure ⟨s, none⟩
    | .obj kvs => match kvs.toList with
      | [(k, v)] => pure ⟨k, (v.getObjValAs? String "ending").toOption⟩
      | _ => throw "expected one key"
    | _ => throw "expected a string or an object"

structure FramesInput where
  ops : List FrameOp
  deriving FromJson

structure FramesAnswer where
  value : List String
  deriving FromJson

/-- Successful messages keep their transient rows until the owning step ends;
interrupted messages and failed attempts retire them when they settle. -/
def frameOk (op : FrameOp) (answer : String) : Bool :=
  (op.name != "openAt" && op.name != "switchAway" || answer == "open") &&
  (answer != "retire" ||
    (match op.name, op.ending with
     | "closeStep", _ => true
     | "finish", some e => e != "complete"
     | _, _ => false))

def FramesSpec (i : FramesInput) (o : FramesAnswer) : Prop :=
  (o.value.length == i.ops.length &&
   (i.ops.zip o.value).all (fun (op, a) => frameOk op a) &&
   -- One attempt retires its transient rows at most once.
   (o.value.filter (· == "retire")).length ≤ 1 &&
   -- A failed or interrupted attempt has retired before its step ends.
   (i.ops.zip o.value).all (fun (op, a) => op.name != "closeStep" || a != "retire" ||
      i.ops.all (fun f => f.name != "finish" || f.ending == some "complete"))) = true

instance (i : FramesInput) (o : FramesAnswer) : Decidable (FramesSpec i o) := by
  unfold FramesSpec; infer_instance

/-- The strict reading of R5 (question Q20a): a successful attempt's transient rows are
replaced by the persisted reply no later than the end of its step. When the attempt last
finished `complete` and published, the step's end must retire its rows. -/
def strictRetired (ops : List FrameOp) (answers : List String) : Bool :=
  let rec go (published : Bool) : List (FrameOp × String) → Bool
    | [] => true
    | (op, a) :: rest =>
      if op.name == "openAt" || op.name == "switchAway" then go false rest
      else if op.name == "finish" then go (op.ending == some "complete" && a == "publish") rest
      else if op.name == "closeStep" then (!published || a == "retire") && go false rest
      else go published rest
  go false (ops.zip answers)

def FramesStrictSpec (i : FramesInput) (o : FramesAnswer) : Prop :=
  (decide (FramesSpec i o) && strictRetired i.ops o.value) = true

instance (i : FramesInput) (o : FramesAnswer) : Decidable (FramesStrictSpec i o) := by
  unfold FramesStrictSpec; infer_instance

end Unit20.Rules
