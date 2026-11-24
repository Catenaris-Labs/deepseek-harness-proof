import Unit46.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit46

theorem admission_bound (s : RedeliveryState) (h : s.admissions ≤ 1) (events : List RedeliveryInput) :
    (events.foldl step s).admissions ≤ 1 := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e <;> cases s with | mk p n => cases p <;> simp_all [step]

theorem redelivery_noop (s : RedeliveryState) (h : s.phase ≠ .fresh) : step s .deliver = s := by
  cases s with | mk p n => cases p <;> simp_all [step]

theorem carrier_independent (s : RedeliveryState) : step (step s .disconnect) .reconnect = s := rfl

theorem cancelled_before_crash :
    ([.deliver,.stop,.drain,.crash,.deliver] : List RedeliveryInput).foldl step {} = ⟨.aborted,1⟩ := rfl

theorem crash_before_drain :
    ([.deliver,.stop,.crash,.drain,.deliver] : List RedeliveryInput).foldl step {} = ⟨.interrupted,1⟩ := rfl

theorem terminal_settlement_survives_every_suffix (s : RedeliveryState) (events : List RedeliveryInput)
    (terminal : s.phase = .aborted ∨ s.phase = .interrupted) :
    events.foldl step s = s := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rcases terminal with h | h <;> cases e <;> simpa [step, h] using ih

/-- Redelivery after the fresh phase preserves the existing admission count. -/
def sharedRefinement : Smh.FnRefinement
    (fun p : Bool × Nat => Model.terminalChoice p.1 p.2 1) (fun s => (step s .deliver).admissions) where
  input := fun s => (decide (s.phase = .fresh), s.admissions)
  output := id
  agrees := by
    intro x
    cases x with | mk phase count => cases phase <;> rfl

/-- Stop, drain, crash, and reconnect preserve the original receipt across redelivery. -/
def redeliveryRefinement : Smh.Refinement
    (⟨{},step⟩ : Smh.Machine RedeliveryState RedeliveryInput) Model.receiptIndex where
  state s := decide (s.phase ≠ .fresh)
  event | .deliver => some true | _ => none
  init := rfl
  step s e := by obtain ⟨p,n⟩ := s; cases e <;> cases p <;> rfl

def durableReceipt (p : Model.PromptIdentity) : Smh.Refinement
    (Model.sessionProtocol {} (fun submit : Bool => if submit then .submit p true else .restart))
    Model.receiptIndex :=
  Model.receiptProjection p

theorem durableReceiptMixed (p : Model.PromptIdentity) :
    Model.promptsSlice.Tracks ((durableReceipt p).state) :=
  Model.promptsSlice.tracks _ (fun _ => rfl)

/-- With the full session alphabet, a receipt also survives claims, user
    admission to the transcript and arbitrary activity for other request IDs. -/
def receiptAcrossSession (p : Model.PromptIdentity) :
    Smh.Refinement Model.sessionMachine Model.receiptIndex := Model.receiptFor p.requestId

theorem redeliveryRefinementInHost :
    Model.HostSubstitution (redeliveryRefinement) :=
  Model.substituteInHost _

theorem durableReceiptInHost (p : Model.PromptIdentity) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (receiptAcrossSession p)) :=
  Model.replayInHost _

end Unit46
