import Lean.Data.Json

/-! Independent judges for `spec/recovery/unit21-host-crash-recovery.md` on the
production cold-repair closer. They do not use the semantic model. -/

open Lean

namespace Unit21.Rules

/-! ### Restores: one message is inserted, then claimed, admitted, removed or its step closed -/

structure RestoreInput where
  ops : List String
  deriving FromJson

structure RestoreAnswer where
  value : List (String × String)
  deriving FromJson

/-- A claimed message whose `user/message` is not on disk is restored once with its
original request and message IDs; an admitted, removed or still queued one is not.
Q21a: once the claiming step has ended without admitting it, either answer is allowed. -/
def RestoreSpec (i : RestoreInput) (o : RestoreAnswer) : Prop :=
  let restored := [("rpc-A", "message-A")]
  if i.ops.contains "claim" && !i.ops.contains "admit" then
    if i.ops.contains "closeStep" then o.value = restored ∨ o.value = [] else o.value = restored
  else o.value = []

instance (i : RestoreInput) (o : RestoreAnswer) : Decidable (RestoreSpec i o) := by
  unfold RestoreSpec; infer_instance

/-! ### Targets: a claimed batch of one steered and one ordinary message -/

structure TargetInput where
  admittedStep : Bool
  admittedTurn : Bool
  boundaries : List Bool
  extraSteps : Option Nat
  extraTurns : Option Nat
  observeRemaining : Option Bool
  deriving FromJson

structure TargetAnswer where
  value : List (List (String × String))
  deriving FromJson

def row (tag : String) : String × String := (s!"rpc-{tag}", s!"message-{tag}")

/-- Restored input returns to the list it was claimed from, ahead of input that was
never claimed; admitted input is not restored. Later boundaries claim as usual: all of
next-step, plus the first of next-turn at a turn boundary. -/
def TargetSpec (i : TargetInput) (o : TargetAnswer) : Prop :=
  let step := (if i.admittedStep then [] else [row "s"]) ++ (List.range (i.extraSteps.getD 0)).map (fun k => row s!"s{k}")
  let turn := (if i.admittedTurn then [] else [row "t"]) ++ (List.range (i.extraTurns.getD 0)).map (fun k => row s!"t{k}")
  let (claims, step', turn') := i.boundaries.foldl (fun (out, step, turn) atTurn =>
    (out ++ [step ++ (if atTurn then turn.take 1 else [])], [], if atTurn then turn.drop 1 else turn))
    (([] : List (List (String × String))), step, turn)
  o.value = [step, turn] ++ claims ++ (if i.observeRemaining.getD false then [step', turn'] else [])

instance (i : TargetInput) (o : TargetAnswer) : Decidable (TargetSpec i o) := by
  unfold TargetSpec; infer_instance

end Unit21.Rules
