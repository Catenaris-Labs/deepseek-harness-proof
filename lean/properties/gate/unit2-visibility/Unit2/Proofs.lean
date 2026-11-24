import Unit2.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit2

/-! Theorems -/

/-- Every step gets exactly one output. -/
theorem replay_length (v : Variant) (s : St) (i : Nat) (ops : List Op) :
    (replay v s i ops).length = ops.length := by
  induction ops generalizing s i with
  | nil => rfl
  | cons op rest ih => simp [replay, ih]

/-- V7: the global view ignores restrictions and scoped registrations. -/
theorem global_view (v : Variant) (s : St) (n : Nm) : visible v s .G n = lookup s .G n := rfl

/-- V5 (exemption): a scope's own registration is always what it sees. -/
theorem own_wins (v : Variant) (s : St) (sc : Sc) (n : Nm) (r : Reg)
    (h : lookup s sc n = some r) : visible v s sc n = some r := by
  cases sc <;> cases v <;> simp [visible, h, Option.or]

/-- Restrictions only narrow: adding a restriction never makes a name visible
that was not, and never changes which registration is seen. -/
theorem restrict_narrows (v : Variant) (s : St) (r : Rst) (sc : Sc) (n : Nm) (reg : Reg)
    (h : visible v { s with rsts := s.rsts ++ [r] } sc n = some reg) :
    visible v s sc n = some reg := by
  have hA : ∀ c, allAdmit { s with rsts := s.rsts ++ [r] } c n = true → allAdmit s c n = true := by
    intro c hc
    simp only [allAdmit, List.filter_append, List.all_append, Bool.and_eq_true] at hc
    exact hc.1
  have hl : ∀ c, lookup { s with rsts := s.rsts ++ [r] } c n = lookup s c n := fun _ => rfl
  cases sc <;> cases v <;> simp only [visible, hl, guardOpt] at h ⊢ <;>
    (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first
    | exact h
    | (simp_all [Option.or, Bool.and_eq_true]; done)
    | (cases hB : lookup s .B n <;> cases hA' : lookup s .A n <;> cases hG : lookup s .G n <;>
        simp_all [Option.or, Bool.and_eq_true])

/-- Restrictions commute: the order in which they were added does not matter. -/
theorem restrict_order (v : Variant) (s : St) (r₁ r₂ : Rst) (sc : Sc) (n : Nm) :
    visible v { s with rsts := s.rsts ++ [r₁, r₂] } sc n
      = visible v { s with rsts := s.rsts ++ [r₂, r₁] } sc n := by
  have h : ∀ c, allAdmit { s with rsts := s.rsts ++ [r₁, r₂] } c n
      = allAdmit { s with rsts := s.rsts ++ [r₂, r₁] } c n := by
    intro c
    simp only [allAdmit, List.filter_append, List.all_append]
    congr 1
    simp only [List.filter_cons, List.filter_nil]
    split <;> split <;> simp [Bool.and_comm]
  cases sc <;> cases v <;> simp only [visible, guardOpt, lookup, h]

/-- V9: the snapshot never shows a registration B cannot see right now. -/
theorem snap_sound (v : Variant) (s : St) (adm : List (Nm × Reg)) (n : Nm) (r : Reg)
    (h : snapView v s adm n = some r) : visible v s .B n = some r := by
  simp only [snapView] at h
  split at h
  · split at h
    · rename_i hv; simp_all
    · contradiction
  · contradiction

/-- V9: the snapshot never shows a name that was not admitted when it was taken. -/
theorem snap_admitted (v : Variant) (s : St) (adm : List (Nm × Reg)) (n : Nm) (r : Reg)
    (h : snapView v s adm n = some r) : adm.lookup n = some r := by
  simp only [snapView] at h
  split at h
  · rename_i r' hl
    split at h
    · simp_all
    · contradiction
  · contradiction

/-- Scoped allow and deny lists decide visibility of a tool name. -/
def sharedRefinement (r : Rst) : Smh.FnRefinement
    (Model.scopeAllows r.allow r.deny) (r.admits) where
  input := id
  output := id
  agrees := by
    intro name
    cases h : r.allow <;> simp [Rst.admits, Model.scopeAllows, h]

def snapshotLifetimeRefinement (v : Variant) : Smh.Refinement
    (⟨{},fun s (e : Nat × Op) => (step v s e.1 e.2).1⟩ : Smh.Machine St _)
    Model.snapshotLifetime where
  state s := (s.snap.isSome,s.closed)
  event | (_, .snap) => some true | (_, .close) => some false | _ => none
  init := rfl
  step s e := by
    obtain ⟨i,op⟩ := e
    cases op <;> simp [step, Model.snapshotLifetime] <;> grind

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.snapshot e))) Model.snapshotLifetime :=
  Model.surfaceProjection k _ Model.CallSurface.snapshot Model.SurfaceOp.snapshot rfl (by intros; rfl)

theorem session_matches_component (k : Model.CardOccurrence) (v : Variant) (events : List (Nat × Op)) :
    let r := snapshotLifetimeRefinement v
    let inputs := events.filterMap r.event
    r.state ((⟨{},fun s (e : Nat × Op) => (step v s e.1 e.2).1⟩ : Smh.Machine St _).run events) = (sessionField k).state
      ((Model.sessionProtocol {} (fun e => .signal k (.snapshot e))).run inputs) := by
  apply Model.same_protocol_trace (snapshotLifetimeRefinement v) (sessionField k)
  simp [sessionField,Model.surfaceProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionFieldDecoder (k : Model.CardOccurrence) : Model.DecoderFor (sessionField k) where
  read
    | .signal j (.snapshot val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionField k) (sessionFieldDecoder k)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionField k) (sessionFieldMixed k) (sessionFieldDecoder k)

/-- Ignoring restart would keep the first snapshot live. With the full input
    alphabet, the final release runs against the reset unit state. -/
theorem restart_changes_snapshot_replay (k : Model.CardOccurrence) :
    let capture := Model.SessionOp.signal k (.snapshot true)
    let release := Model.SessionOp.signal k (.snapshot false)
    let target := Model.protocolExecution (Model.surfaceSlice k) (sessionField k) (sessionFieldDecoder k)
    (target.run [capture,release]).2 = (true,true) ∧
    (target.run [capture,.restart,release]).2 = (false,false) := by
  constructor <;> simp [Model.protocolExecution,Smh.Machine.run,Smh.Machine.runFrom,sessionFieldDecoder,
    sessionField,Model.surfaceProjection,Model.surfaceSlice,Model.surfaceMachine,Model.advanceSurface,
    Model.surfaceChange,Model.surfaceStep,Model.snapshotLifetime,Model.restartSurface] <;> rfl

theorem snapshotLifetimeRefinementInHost (v : Variant) :
    Model.HostSubstitution (snapshotLifetimeRefinement v) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

end Unit2
