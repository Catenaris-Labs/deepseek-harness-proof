import Unit52.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit52

attribute [local simp] Model.consent

theorem both_grants_required (c : Consent) :
    canWrite c = true ↔ c.parent = true ∧ c.child = true := by simp [canWrite]

theorem parent_grant_alone : canWrite ⟨true, false⟩ = false := rfl

theorem parent_refusal (child : Bool) : canWrite ⟨false, child⟩ = false := rfl

theorem denial_absorbs_arbitrary_suffix (events : List ConsentEvent) :
    events.foldl step .denied = .denied := by
  induction events with
  | nil => rfl
  | cons e rest ih => simpa [step] using ih

theorem write_requires_ordered_consent (p c : Bool) :
    ([.parentReply p, .childReply c, .write].foldl step .parentPending = .written) ↔
      p = true ∧ c = true := by cases p <;> cases c <;> decide

theorem early_child_grant_is_not_banked :
    [.childReply true, .parentReply true, .write].foldl step .parentPending = .childPending := rfl

def consentRefinement : Smh.Refinement
    (⟨.parentPending,step⟩ : Smh.Machine ConsentStage ConsentEvent)
    (Model.orderedConsent ([0,1] : List Nat)) where
  state := outstanding
  event | .parentReply v => some (.answer 0 v) | .childReply v => some (.answer 1 v) | .write => some .perform
  init := rfl
  step s e := by
    cases e with
    | parentReply v | childReply v => cases v <;> cases s <;> rfl
    | write => cases s <;> rfl

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.inFlightProtocol k {} Model.SurfaceOp.grantLevel) (Model.orderedConsent ([0,1] : List Nat)) :=
  Model.consentProjection k {}

theorem session_matches_component (k : Model.CardOccurrence)  (events : List (ConsentEvent)) :
    let r := consentRefinement
    let inputs := events.filterMap r.event
    r.state ((⟨.parentPending,step⟩ : Smh.Machine ConsentStage _).run events) = (sessionField k).state
      ((Model.inFlightProtocol k {} Model.SurfaceOp.grantLevel).run inputs) := by
  apply Model.same_protocol_trace (consentRefinement) (sessionField k)
  simp [sessionField,Model.consentProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionFieldDecoder (k : Model.CardOccurrence) : Model.LiveDecoderFor (sessionField k) where
  read
    | .signal j (.grantLevel val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionField k) (sessionFieldDecoder k)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionField k) (sessionFieldMixed k) (sessionFieldDecoder k)

theorem consentRefinementInHost :
    Model.HostSubstitution (consentRefinement) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

end Unit52
