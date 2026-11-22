import Lean.Data.Json
open Lean
namespace Unit39

inductive Record (α : Type) where
  | complete (value : α)
  | fragment

/-- Logical records after decoding, including complete lines in a partial frame. -/
def prefixRows : List (Record α) → List α
  | [] | .fragment :: _ => []
  | .complete a :: rest => a :: prefixRows rest

theorem torn_tail (xs : List α) (rest : List (Record α)) :
    prefixRows (xs.map Record.complete ++ .fragment :: rest) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simpa [prefixRows] using ih

inductive Outcome where | unknown | success
  deriving DecidableEq, FromJson
structure Stored where
  callId : String
  source : Nat
  outcome : Outcome
  deriving DecidableEq, FromJson

def recover (id : String) (seq : Nat) (saved : Option Stored) : Stored :=
  saved.getD ⟨id,seq,.unknown⟩

theorem missing_result_is_unknown (id : String) (seq : Nat) :
    recover id seq none = ⟨id,seq,.unknown⟩ := rfl
theorem complete_result_preserved (id : String) (seq : Nat) (saved : Stored) :
    recover id seq (some saved) = saved := rfl
theorem recover_twice (id : String) (seq : Nat) (s : Option Stored) :
    recover id seq (some (recover id seq s)) = recover id seq s := rfl

/-- For an operation whose policy asks on every invocation, only the grant for
    the new request can authorize execution. -/
def mayRun (current : String) (grants : List String) := grants.contains current
theorem old_grant_does_not_authorize (old fresh : String) (h : fresh ≠ old) :
    mayRun fresh [old] = false := by simp [mayRun, h]
theorem fresh_grant_authorizes (fresh : String) (gs : List String) :
    mayRun fresh (fresh :: gs) = true := by simp [mayRun]

structure Trace where
  oldId : String
  seq : Nat
  saved : Option Stored
  passive : Stored
  persisted : Stored
  lastBoot : Stored
  oldGrant : String
  freshAsk : String
  decisions : List String
  beforeWake : Nat
  beforeAnswer : Nat
  executions : List String
  sawUnknown : Bool
  deriving FromJson

def judge (mode : String) (t : Trace) : Option String := Id.run do
  if !["allow","deny","preserve"].contains mode then return some "mode"
  let known := mode == "preserve"
  if t.oldId != "u39-old" || t.saved != (if known then some ⟨t.oldId,t.seq,.success⟩ else none) then return some "boundary"
  let r := recover t.oldId t.seq t.saved
  if [t.passive,t.persisted,t.lastBoot] != [r,r,r] then return some "wrong recovery"
  if t.beforeWake != 1 || t.beforeAnswer != 1 then return some "premature execution"
  if t.oldGrant.isEmpty || t.sawUnknown == known then return some "model history"
  if known then
    if !t.freshAsk.isEmpty || t.decisions != ["allowed-once"] then return some "unexpected proposal"
  else if t.freshAsk.isEmpty || mayRun t.freshAsk [t.oldGrant] then return some "inherited grant"
  else if t.decisions != ["allowed-once", if mode == "allow" then "allowed-once" else "rejected"] then return some "decision"
  if t.executions != (if mode == "allow" then ["u39-old","u39-new"] else ["u39-old"]) then return some "wrong effects"
  return none
end Unit39
