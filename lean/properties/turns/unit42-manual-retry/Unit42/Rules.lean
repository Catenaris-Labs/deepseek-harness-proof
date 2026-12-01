import Lean.Data.Json

/-! Independent judge for M1 and M2 of `spec/turns/unit42-manual-retry.md` on the
continuation projection. It folds a journal prefix itself and checks only the
projection's public view, the eligible turn end (`ending`). It does not use the
semantic model. Which error codes qualify is open (Q42a). -/

open Lean

namespace Unit42.Rules

structure Message where
  kind : String
  appended : Bool
  nonempty : Bool
  deriving FromJson

/-- A journal event: a bare event name, a user message, or a turn end. -/
inductive LogEvent where
  | named (name : String)
  | message (m : Message)
  | endTurn (failed : Bool) (stopped : Bool)

instance : FromJson LogEvent where
  fromJson? j := match j with
    | .str s => pure (.named s)
    | _ => do
      if let .ok m := j.getObjValAs? Message "message" then return .message m
      let phase ← (← j.getObjVal? "endTurn").getObjVal? "phase"
      match phase with
      | .str "stopped" => pure (.endTurn false true)
      | .str _ => pure (.endTurn false false)
      | _ => pure (.endTurn true false)

structure Input where
  ops : List LogEvent
  deriving FromJson

structure Answer where
  ending : Option Nat
  deriving FromJson

structure Fold where
  admitted : Bool := false
  failedLast : Bool := false
  ending : Option Nat := none
  open_ : Bool := false

/-- M1 M2: what the journal prefix allows `ending` to be. -/
def fold (f : Fold) (seq : Nat) : LogEvent → Fold
  | .named "turnStart" => { ending := none, open_ := true }
  | .named "attempt" => { f with failedLast := true }
  | .named "stepStart" | .named "assistantMessage" => { f with failedLast := false }
  | .named _ => f
  | .message m =>
      if m.appended && ((m.kind == "user" && m.nonempty) || (m.kind == "retry" && !m.nonempty))
      then { f with admitted := true } else f
  | .endTurn failed _ =>
      { ending := if failed && f.admitted && f.failedLast then some seq else none }

def allowed (f : Fold) : List (Option Nat) :=
  match f.ending with
  | some s => [some s, none]   -- Q42a: the error code may or may not qualify.
  | none => [none]

def Spec (i : Input) (o : Answer) : Prop :=
  let (f, _) := i.ops.foldl (fun (f, seq) e => (fold f seq e, seq + 1)) (({} : Fold), 0)
  (allowed f).contains o.ending = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit42.Rules
