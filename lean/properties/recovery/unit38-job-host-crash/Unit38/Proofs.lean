import Unit38.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit38

attribute [local simp] Model.acceptedValue

theorem cold_follow_has_no_ring (id : Model.JobId) (s : JobRecoveryState) :
    retained id (restart s) = none := by simp [retained, restart]

theorem histories_survive_different_live_tails (a b : JobRecoveryState)
    (journal : a.history = b.history) (effects : a.runs = b.runs) :
    restart a = restart b := by
  cases a; cases b; simp_all [restart]

theorem keeps_registration_and_evidence (s : JobRecoveryState) : (restart s).history = s.history := rfl

theorem missing_settlement_stays_incomplete (s : JobRecoveryState) (h : s.history.settlement = none) :
    (restart s).history.settlement = none := h

theorem terminal_survives (s : JobRecoveryState) (v : String) (h : s.history.settlement = some v) :
    (restart s).history.settlement = some v := h

theorem registry_and_ring_lost (s : JobRecoveryState) : (restart s).live = false ∧ (restart s).ring = [] := ⟨rfl,rfl⟩

theorem no_replay (s : JobRecoveryState) : (restart s).runs = s.runs := rfl

theorem restart_twice (s : JobRecoveryState) : restart (restart s) = restart s := rfl

theorem consumed_prefix_not_reread (s : JobRecoveryState) (savedPrefix tail : List String)
    (live : s.live = true) (ring : s.ring = savedPrefix ++ tail) (saved : s.history.saved = savedPrefix) :
    (step s (.saveRead tail.length)).history.saved = savedPrefix ++ tail ∧
    unread (step s (.saveRead tail.length)) = [] := by
  simp [step, unread, live, saved, ring, List.drop_append]

theorem oversized_stream_stays_out_of_notice (limit : Nat) (head : String) (ring tail : List String)
    (large : limit < (String.join ring).utf8ByteSize) : inlineOutput limit head ring tail = [] := by
  simp [inlineOutput, Nat.not_le.mpr large]

theorem cold_job_ignores_stale_producer (s : JobRecoveryState) (events : List JobRecoveryEvent) :
    events.foldl step (restart s) = restart s := by
  induction events with
  | nil => rfl
  | cons e es ih => cases e <;> simpa [step,restart] using ih

def bufferRefinement (initial : JobRecoveryState) : Smh.Refinement
    (⟨initial,step⟩ : Smh.Machine JobRecoveryState JobRecoveryEvent) (Model.followBuffer (bufferView initial)) where
  state := bufferView
  event | .append x => some (.append x) | .finish .. => some .finish | .crash => some .crash | .saveRead _ | .stopTurn => none
  init := rfl
  step s e := by
    cases e <;> cases live : s.live <;> cases settled : s.history.settlement <;>
      simp [step, bufferView, Model.followBuffer, live, settled, restart]

def sessionJobBuffer (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement
    (Model.sessionProtocol (Model.startSessionJob k job) (fun e : Model.FollowOp => match e with
      | .crash => .restart | op => .signal k (.job job op)))
    (Model.followBuffer (some (true,[]))) :=
  Model.jobBufferProjection k job

theorem sessionJobBufferMixed (k : Model.CardOccurrence) (job : Model.JobId) :
    (Model.surfaceSlice k).Tracks ((sessionJobBuffer k job).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionJobBufferExecution (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionJobBuffer k job) (Model.jobBufferDecoder k job)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionJobBuffer k job) (sessionJobBufferMixed k job) (Model.jobBufferDecoder k job)

theorem bufferRefinementInHost (initial : JobRecoveryState) :
    Model.HostSubstitution (bufferRefinement initial) :=
  Model.substituteInHost _

theorem sessionJobBufferInHost (k : Model.CardOccurrence) (job : Model.JobId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionJobBufferExecution k job)) :=
  Model.replayInHost _

end Unit38
