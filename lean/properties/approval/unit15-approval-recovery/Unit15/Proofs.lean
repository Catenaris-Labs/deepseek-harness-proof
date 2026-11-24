import Unit15.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit15

def visible (host : Host) (slot : RequestSlot) (window : BrowserWindow) : Prop :=
  (get host slot).phase = .pending ∧ (host.generation window).isSome = true

theorem recovery_preserves_audit (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Option Nat) :
    get (setGeneration host window generation) slot = get host slot := by
  cases slot <;> rfl

theorem reconnect_replays_pending (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (pending : (get host slot).phase = .pending) :
    visible (setGeneration host window (some generation)) slot window := by
  refine ⟨(recovery_preserves_audit host slot window (some generation)).symm ▸ pending, ?_⟩
  simp [setGeneration]

theorem reconnect_cannot_replay_settled (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (choice : Choice) (settled : (get host slot).phase = .settled choice) :
    ¬ visible (setGeneration host window (some generation)) slot window := by
  simp [visible, recovery_preserves_audit, settled]

theorem stale_generation_has_no_effect (host : Host) (slot : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (choice : Choice) (stale : host.generation window ≠ some generation) :
    answer host slot window generation choice = host := by
  simp [answer, stale]

theorem reply_cannot_settle_other_approval (host : Host) (slot other : RequestSlot) (window : BrowserWindow)
    (generation : Nat) (choice : Choice) (different : other ≠ slot) :
    get (answer host slot window generation choice) other = get host other := by
  cases slot <;> cases other <;> simp_all [answer, get] <;>
    split <;> rfl

theorem first_reply_wins (request : PendingRequest) (winner loser : Choice)
    (pending : request.phase = .pending) :
    close (close request winner) loser = close request winner := by
  simp [close, pending]

theorem duplicate_or_lost_receipt_retry_is_inert (request : PendingRequest) (choice : Choice) :
    close (close request choice) choice = close request choice := by
  cases h : request.phase <;> simp [close, h]

def consistent (request : PendingRequest) : Prop :=
  request.audit = match request.phase with
    | .pending => []
    | .settled choice => [choice]

theorem close_preserves_single_settlement (request : PendingRequest) (choice : Choice)
    (valid : consistent request) : consistent (close request choice) := by
  cases h : request.phase <;> simp_all [close, consistent]

theorem arbitrary_replies_settle_at_most_once (choices : List Choice) (request : PendingRequest)
    (valid : consistent request) : (choices.foldl close request).audit.length ≤ 1 := by
  induction choices generalizing request with
  | nil =>
    cases h : request.phase <;> simp_all [consistent]
  | cons choice remaining ih =>
    exact ih (close request choice) (close_preserves_single_settlement request choice valid)

theorem denied_does_not_execute (request : PendingRequest) (pending : request.phase = .pending) :
    runs (close request .deny) = false := by
  simp [runs, close, pending]

/-- Only the first decision appends to the request audit. -/
def sharedRefinement (r : PendingRequest) : Smh.FnRefinement
    (fun choice => Model.terminalChoice (decide (r.phase = .pending)) r.audit (r.audit ++ [choice])) (fun choice => (close r choice).audit) where
  input := id
  output := id
  agrees := by
    intro x
    cases r with | mk p a => cases p <;> rfl

/-- Applies to replies already delivered by the active browser generation. -/
def firstReplyRefinement : Smh.Refinement
    (⟨{},close⟩ : Smh.Machine PendingRequest Choice) (Model.firstDecision (α := Choice) none) where
  state r := match r.phase with | .pending => none | .settled c => some c
  event := some
  init := rfl
  step r c := by obtain ⟨phase,audit⟩ := r; cases phase <;> rfl

def generationRefinement (watched : BrowserWindow) : Smh.Refinement
    (⟨{},trafficStep⟩ : Smh.Machine Host WindowTraffic) (Model.currentValue (none : Option Nat)) where
  state h := h.generation watched
  event | .mount w g => if watched = w then some g else none | .respond .. => none
  init := rfl
  step h e := by
    cases e with
    | mount w g => by_cases hw : watched = w <;> simp [trafficStep,setGeneration,Model.currentValue,hw]
    | respond slot w g c =>
      by_cases ok : h.generation w = some g <;> cases slot <;> simp [trafficStep,answer,ok]

def sessionWindow (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (.panel e)))
    Model.approvalWindow where
  state s := (s.surfaces k).panel
  event := some
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionWindowMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionWindow k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionWindowExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.approvalWindow :=
  Model.panelChannel.project k

theorem firstReplyRefinementInHost :
    Model.HostSubstitution (firstReplyRefinement) :=
  Model.substituteInHost _

theorem generationRefinementInHost (watched : BrowserWindow) :
    Model.HostSubstitution (generationRefinement watched) :=
  Model.substituteInHost _

theorem sessionWindowInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionWindowExecution k)) :=
  Model.replayInHost _

theorem refresh_rejects_stale_generation (s : Model.SessionState) (a : Model.ApprovalId)
    (k : Model.CardOccurrence) (old fresh : Nat) (apart : old ≠ fresh) (pending : s.asks a = some ⟨k,none⟩) :
    let advance := Model.installedStep (Model.currentValue (none : Option Nat)) id
      (windowPort .left .first k a) (generationRefinement .left).event
    let mounted := advance (s,some old) (.component (.mount .left (some fresh)))
    (advance mounted (.component (.respond .first .left old .allow))).1 = s ∧
      (advance mounted (.component (.respond .first .left fresh .allow))).1.asks a =
        some ⟨k,some .allowed⟩ := by
  simp [Model.installedStep,Model.portTransition,windowPort,Model.ComponentLifetime.admits,Model.ComponentLifetime.discard,
    Model.currentValue,Smh.Machine.runFrom,generationRefinement,pending,Ne.symm apart,Model.sessionStep,Model.putAt]

/-- A native journal alone cannot recover the mounted generation: distinct
    explicit gateway events have equal journal states and unequal public views. -/
theorem mount_generation_not_in_journal (s : Model.SessionState) (a : Model.ApprovalId)
    (k : Model.CardOccurrence) (i j : Nat) (apart : i ≠ j) :
    let mount := fun g => Model.installedStep (Model.currentValue (none : Option Nat)) id
      (windowPort .left .first k a) (generationRefinement .left).event (s,none) (.component (.mount .left (some g)))
    (mount i).1 = (mount j).1 ∧ (mount i).2 ≠ (mount j).2 := by
  simp [Model.installedStep,Model.portTransition,windowPort,Model.ComponentLifetime.admits,Model.ComponentLifetime.discard,
    Model.currentValue,Smh.Machine.runFrom,generationRefinement,apart]

end Unit15
