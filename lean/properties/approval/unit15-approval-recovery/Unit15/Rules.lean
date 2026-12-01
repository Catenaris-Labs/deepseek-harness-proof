import Lean.Data.Json

/-! Independent judge for R1–R3 of `spec/approval/unit15-approval-recovery.md` on the
gateway component trace. It reads the operations and observed checkpoints and does
not use the semantic model. Both requests (`first`, `second`) are asked before the
first operation; windows are `left` and `right`. -/

open Lean

namespace Unit15.Rules

structure Op where
  cmd : String
  window : String
  slot : Option String := none
  choice : Option String := none
  deriving FromJson

structure Input where
  ops : List Op
  deriving FromJson

structure Checkpoint where
  receipt : Option String
  decisions : List (List String)
  pending : Nat
  visible : List (List Bool)
  deriving FromJson

structure Answer where
  steps : List Checkpoint
  deriving FromJson

def keys : List String := ["first", "second"]
def windows : List String := ["left", "right"]

/-- A saved reply remembers the connection generation it was prepared on. -/
structure Saved where
  generation : Nat
  slot : String
  outcome : String

structure Expected where
  generation : String → Nat := fun _ => 0
  connected : String → Bool := fun _ => false
  saved : String → Option Saved := fun _ => none
  decided : String → List String := fun _ => []

def pending (s : Expected) (k : String) : Bool := (s.decided k).isEmpty

/-- The next state and whether the delivered reply must be acknowledged as accepted. -/
def next (s : Expected) (op : Op) : Expected × Bool :=
  match op.cmd with
  | "connect" => ({ s with generation := fun w => if w == op.window then s.generation w + 1 else s.generation w,
                           connected := fun w => w == op.window || s.connected w }, false)
  | "disconnect" => ({ s with connected := fun w => w != op.window && s.connected w }, false)
  | "save" =>
      let outcome := if op.choice == some "allow" then "allowed-once" else "rejected"
      ({ s with saved := fun w => if w == op.window
           then some ⟨s.generation op.window, op.slot.getD "", outcome⟩ else s.saved w }, false)
  | _ =>
      match s.saved op.window with
      | none => (s, false)
      | some r =>
          -- R2: the first valid reply on a live stream decides its own request.
          -- R3: a reply from a retired stream or for a settled request decides nothing.
          if s.connected op.window && s.generation op.window == r.generation && pending s r.slot then
            ({ s with decided := fun k => if k == r.slot then [r.outcome] else s.decided k }, true)
          else (s, false)

/-- R1: a connected window shows exactly the requests that are still pending. -/
def checkpointOk (s : Expected) (accepted : Bool) (c : Checkpoint) : Bool :=
  (!accepted || c.receipt == some "ok") &&
    c.decisions == keys.map s.decided &&
    c.pending == (keys.filter (pending s)).length &&
    c.visible == windows.map (fun w => keys.map fun k => s.connected w && pending s k)

def run (s : Expected) : List Op → List Checkpoint → Bool
  | [], [] => true
  | op :: ops, c :: cs => let (s', accepted) := next s op; checkpointOk s' accepted c && run s' ops cs
  | _, _ => false

def Spec (i : Input) (o : Answer) : Prop := run {} i.ops o.steps = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit15.Rules
