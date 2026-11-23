import Model.Session

namespace Model

/-- Change only the batch writer and execution-field policy. The recorded patch
    stack uses (true,false); the separate Unit 4 patch freezes the fields. -/
def executionMachine (checkIds freeze : Bool) : Smh.Machine SessionState SessionOp where
  init := {}
  step s e := match e with
    | .batch t n calls => admitSessionBatch checkIds s t n calls
    | .dispatch k before after allowed => dispatchSession freeze s k before after allowed
    | _ => sessionStep s e

theorem stack_execution_step (s : SessionState) (e : SessionOp) :
    (executionMachine true false).step s e = sessionStep s e := by cases e <;> rfl

/-- Rejection leaves even the previous session history, pending calls and visits intact. -/
theorem reject_entire_duplicate_batch (s : SessionState) (t n : Nat) (calls : List (ToolCallId × CallHead))
    (duplicate : ¬(calls.map Prod.fst).Nodup) :
    (executionMachine true freeze).step s (.batch t n calls) = s := by
  simp [executionMachine,admitSessionBatch,duplicate]

theorem original_duplicate_breaks_readback (t n : Nat) (id : ToolCallId) (a b : CallHead)
    (suffix : List CallLogAction) :
    let after := (executionMachine false false).run [.batch t n [(id,a),(id,b)]]
    after.outstanding = [⟨t,n,id⟩,⟨t,n,id⟩] ∧ replayable [] (after.history ++ suffix) = false := by
  simp [executionMachine,Smh.Machine.run,Smh.Machine.runFrom,admitSessionBatch,replayable]

theorem dispatch_observation (s : SessionState) (k : CardOccurrence) (r : RunSlot)
    (seen : s.runs k = some r) (fresh : s.visits k = none)
    (live : r.phase = .running) (openCall : r.result = none)
    (freeze : Bool) (before after : List HeadAssignment) (canEnter : CallHead → Bool) :
    let effective := if freeze then r.declared else applyAssignments r.declared before
    ((executionMachine checked freeze).step s (.dispatch k before after canEnter)).visits k =
      some ⟨r.declared, acceptedValue (canEnter effective) effective, if freeze then r.declared else applyAssignments effective after⟩ := by
  simp [executionMachine,dispatchSession,putAt,seen,fresh,live,openCall]

theorem frozen_dispatch_agrees_with_journal (s : SessionState) (k : CardOccurrence) (r : RunSlot)
    (seen : s.runs k = some r) (fresh : s.visits k = none)
    (live : r.phase = .running) (openCall : r.result = none)
    (before after : List HeadAssignment) (canEnter : CallHead → Bool) :
    (((executionMachine checked true).step s (.dispatch k before after canEnter)).visits k).map
      DispatchVisit.bound = some true := by
  rw [dispatch_observation s k r seen fresh live openCall]
  cases h : canEnter r.declared <;> simp [DispatchVisit.bound,auditBinding,acceptedValue,h]

theorem original_dispatch_can_disagree (s : SessionState) (k : CardOccurrence) (r : RunSlot)
    (seen : s.runs k = some r) (fresh : s.visits k = none)
    (live : r.phase = .running) (openCall : r.result = none)
    (before after : List HeadAssignment) (canEnter : CallHead → Bool)
    (changed : let body := applyAssignments r.declared before
      applyAssignments body after ≠ r.declared ∨ (canEnter body = true ∧ body ≠ r.declared)) :
    (((executionMachine checked false).step s (.dispatch k before after canEnter)).visits k).map
      DispatchVisit.bound = some false := by
  rw [dispatch_observation s k r seen fresh live openCall]
  rcases changed with h | ⟨enter,h⟩
  · simp [DispatchVisit.bound,auditBinding,h]
  · simp [DispatchVisit.bound,auditBinding,acceptedValue,enter,h]

/-- The same single field assignment and tool view drive both policies. The real
    observer may still disagree when the tool lookup disallows entry. -/
theorem rename_separates_session_policies (s : SessionState) (k : CardOccurrence) (r : RunSlot)
    (seen : s.runs k = some r) (fresh : s.visits k = none) (live : r.phase = .running)
    (openCall : r.result = none) (name : ToolName) (different : name ≠ r.declared.name)
    (canEnter : CallHead → Bool) :
    let op := SessionOp.dispatch k [.name name] [] canEnter
    (((executionMachine checked false).step s op).visits k).map DispatchVisit.bound = some false ∧
    (((executionMachine checked true).step s op).visits k).map DispatchVisit.bound = some true := by
  refine ⟨original_dispatch_can_disagree s k r seen fresh live openCall _ _ _ (Or.inl ?_),
    frozen_dispatch_agrees_with_journal s k r seen fresh live openCall _ _ _⟩
  exact fun eq => different (congrArg CallHead.name eq)

end Model
