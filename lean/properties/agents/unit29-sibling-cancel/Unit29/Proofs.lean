import Unit29.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit29

attribute [local simp] Model.childNotice

local instance : FromJson Model.InvocationKey := ⟨Model.decodeInvocationKey "session"⟩

theorem stop_is_scoped (s : Children) (a b : Model.InvocationKey) (h : a.sessionId ≠ b.sessionId) :
    requestStop s a b = s b := by
  have hba : b ≠ a := fun e => h (congrArg Model.InvocationKey.sessionId e.symm)
  simp [requestStop, hba]

theorem late_value_is_discarded (s : Children) (a : Model.InvocationKey) (v : String) (h : s a = .running) :
    finish (requestStop s a) a v a = .aborted := by simp [finish, requestStop, h]

theorem finishes_commute (s : Children) (a b : Model.InvocationKey) (va vb : String) (h : a ≠ b) :
    finish (finish s a va) b vb = finish (finish s b vb) a va := by
  funext k
  by_cases ha : k = a <;> by_cases hb : k = b <;> simp_all [finish]

theorem sibling_completes_with_own_value (s : Children) (a b : Model.InvocationKey) (late ok : String)
    (h : a.sessionId ≠ b.sessionId) (hb : s b = .running) :
    finish (finish (requestStop s a) a late) b ok b = .completed ok := by
  have hba : b ≠ a := fun e => h (congrArg Model.InvocationKey.sessionId e.symm)
  simp [finish, requestStop, hba, hb]

theorem late_value_absent_from_notice (s : Children) (k : Model.InvocationKey) (v : String) (h : s k = .running) :
    notice k (finish (requestStop s k) k v k) = some ⟨k.sessionId, "aborted", []⟩ := by
  rw [late_value_is_discarded _ _ _ h]; rfl

theorem both_schedules_report_only_sibling_value (a b : Model.InvocationKey) (late ok : String)
    (h : a.sessionId ≠ b.sessionId) (lateFirst : Bool) :
    let pending := requestStop (fun _ => .running) a
    let finalState := if lateFirst then finish (finish pending a late) b ok else finish (finish pending b ok) a late
    notice a (finalState a) = some ⟨a.sessionId, "aborted", []⟩ ∧
      notice b (finalState b) = some ⟨b.sessionId, "completed", [ok]⟩ := by
  have hab : a ≠ b := fun e => h (congrArg Model.InvocationKey.sessionId e)
  cases lateFirst <;> simp [finish, requestStop, notice, hab, Ne.symm hab]

/-- Stopping an invocation is local to the selected running child. -/
def sharedRefinement (s : Children) (k : Model.InvocationKey) : Smh.FnRefinement
    (fun target => Model.terminalChoice (decide (k = target ∧ s k = .running)) (s k) .stopping) (fun target => requestStop s target k) where
  input := id
  output := id
  agrees := by
    intro x
    simp [requestStop, Model.terminalChoice]

/-- The completing child observes the same terminal choice in either scheduler. -/
def completionRefinement (s : Children) (owner : Model.InvocationKey) : Smh.FnRefinement
    (fun value => Model.finishChild value (s owner)) (fun value => finish s owner value owner) where
  input := id
  output := id
  agrees v := by cases h : s owner <;> simp [finish, Model.finishChild, h]

def systemRefinement (initial : Model.SystemState α) : Smh.Refinement (Model.system initial)
    (childMachine initial.children) where
  state s := s.children
  event
    | .stop k => some (.stop k)
    | .finish k v => some (.finish k v)
    | _ => none
  init := rfl
  step s e := by
    funext k
    cases e with
    | answer | claim => rfl
    | stop target =>
      by_cases h : k = target
      · subst k
        cases hp : s.children target <;> simp [Model.system, Model.putAt, Model.stopChild,
          childMachine, requestStop, hp]
      · simp [Model.system, Model.putAt, childMachine, requestStop, h]
    | finish target value =>
      by_cases h : k = target
      · subst k
        cases hp : s.children target <;> simp [Model.system, Model.putAt, Model.finishChild,
          childMachine, finish, hp]
      · simp [Model.system, Model.putAt, childMachine, finish, h]

theorem cancelled_approval_has_no_success_notice (s : Model.SystemState α) (k : Model.InvocationKey)
    (pending : s.decisions k = none) (running : s.children k = .running)
    (events : List Model.SystemEvent) :
    let stopped := (Model.system s).step s (.stop k)
    let final := (Model.system stopped).run events
    final.decisions k = some .cancelled ∧
      (notice k (final.children k) = none ∨
       notice k (final.children k) = some ⟨k.sessionId, "aborted", []⟩) := by
  obtain ⟨hd, h | h⟩ := Model.stopped_child_rejects_late_results s k pending running events
  · exact ⟨hd, Or.inl (by simp only [Model.childView] at h; rw [h]; rfl)⟩
  · exact ⟨hd, Or.inr (by simp only [Model.childView] at h; rw [h]; rfl)⟩

def routedChildRefinement (b : Model.JournalScope) (initial : {h // b.ready h}) :
    Smh.Refinement (Model.scopedHost b initial) (childMachine (b.view initial.val).children) :=
  (Model.journalSystemProjection b initial).trans (systemRefinement _)

theorem noticeAtMixed (key : Model.InvocationKey) (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks (fun s => (s.runs k).bind (fun r => notice key r.phase)) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

def completionInputs (key : Model.InvocationKey) (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (Model.SessionOp.finish k))
    (⟨none,fun (st : Option Model.ChildPhase) v => st.map fun p => finish (fun _ => p) key v key⟩ :
      Smh.Machine _ String) where
  state s := (s.runs k).map Model.RunSlot.phase
  event := some
  init := rfl
  step s v := by
    cases h : s.runs k with
    | none => simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h]
    | some row => cases phase : row.phase <;>
        simp [Model.sessionProtocol,Model.sessionStep,Model.updateRun,Model.putAt,h,phase,finish,Model.finishChild]

theorem completionInputsMixed (key : Model.InvocationKey) (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((completionInputs key k).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def completionDecoder (key : Model.InvocationKey) (k : Model.CardOccurrence) :
    Model.DecoderFor (completionInputs key k) where
  read | .finish j v => if j = k then some v else none | _ => none
  sound := by intro e x h; split at h <;> simp_all <;> grind
  covers x := by simp

def completionExecution (key : Model.InvocationKey) (k : Model.CardOccurrence) : Smh.Refinement Model.hostJournal
    (Model.protocolExecution Model.directorySlice (completionInputs key k) (completionDecoder key k)) :=
  (Model.journalProjection key.sessionId).trans (Model.protocolExecutionProjection Model.directorySlice
    (completionInputs key k) (Model.directorySlice.tracks _ (fun _ => rfl)) (completionDecoder key k))

theorem systemRefinementInHost (initial : Model.SystemState α) :
    Model.HostSubstitution (systemRefinement initial) :=
  Model.substituteInHost _

theorem completionInputsInHost (key : Model.InvocationKey) (k : Model.CardOccurrence) :
    Model.HostReplayLaw (completionExecution key k) :=
  Model.replayInHost _

end Unit29
