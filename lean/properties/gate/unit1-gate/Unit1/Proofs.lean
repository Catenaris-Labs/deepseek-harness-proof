import Unit1.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit1

/-! ## Lemmas about guards -/

theorem firstDeny_none_iff (gs : List Bool) : firstDeny gs = none ↔ gs.any id = false := by
  induction gs with
  | nil => simp [firstDeny]
  | cons g t ih => cases g <;> simp [firstDeny, ih]

theorem firstDeny_le (gs : List Bool) (k : Nat) (h : firstDeny gs = some k) : k + 1 ≤ gs.length := by
  induction gs generalizing k with
  | nil => simp [firstDeny] at h
  | cons g t ih =>
    cases g with
    | true => simp [firstDeny] at h; simp; omega
    | false =>
      simp [firstDeny] at h
      obtain ⟨k', hk', rfl⟩ := h
      have := ih k' hk'
      simp; omega

/-- When the body runs, exactly these conditions hold. Every other theorem
    about `runs` follows from this one. -/
theorem runs_iff (v : Model.LookupTiming) (i : GateInput) :
    (semantics v i).runs = true ↔
      i.abort ≠ .entry ∧ i.tool = .echo ∧ (decision i).1 = .allow ∧
      i.guards.any id = false ∧ i.wrapper = .next ∧
      i.abort ≠ .pre ∧ i.abort ≠ .wrapper := by
  rw [← firstDeny_none_iff]
  unfold semantics
  rcases i with ⟨tool, pre, approval, hasAgent, guards, abort, wrapper⟩
  cases tool <;> cases wrapper <;> cases abort <;> cases v <;>
    simp only [dispatch] <;>
    (rcases hd : decision _ with ⟨d, asked⟩) <;>
    (cases d) <;>
    (cases hf : firstDeny guards) <;>
    simp_all

/-! ## Rule 1: a denial is never overturned -/

theorem deny_is_final (v : Model.LookupTiming) (i : GateInput) (h : i.pre = .deny) :
    (semantics v i).runs = false := by
  cases hr : (semantics v i).runs
  · rfl
  · have := (runs_iff v i).mp hr
    simp [decision, h] at this

theorem cancel_is_final (v : Model.LookupTiming) (i : GateInput) (h : i.pre = .cancel) :
    (semantics v i).runs = false := by
  cases hr : (semantics v i).runs
  · rfl
  · have := (runs_iff v i).mp hr
    simp [decision, h] at this

theorem guard_denial_is_final (v : Model.LookupTiming) (i : GateInput) (h : true ∈ i.guards) :
    (semantics v i).runs = false := by
  cases hr : (semantics v i).runs
  · rfl
  · have ⟨_, _, _, hany, _⟩ := (runs_iff v i).mp hr
    have : i.guards.any id = true := List.any_eq_true.mpr ⟨true, h, rfl⟩
    simp_all

/-- Adding a guard never lets a call through that was blocked. -/
theorem guards_only_narrow (v : Model.LookupTiming) (i : GateInput) (g : Bool)
    (h : (semantics v { i with guards := g :: i.guards }).runs = true) :
    (semantics v i).runs = true := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (runs_iff v _).mp h
  apply (runs_iff v i).mpr
  refine ⟨h1, h2, ?_, ?_, h5, h6, h7⟩
  · simpa [decision] using h3
  · simp at h4 ⊢; exact h4.2

/-- The order guards are registered in does not change whether the body runs. -/
theorem guard_order_irrelevant (v : Model.LookupTiming) (i : GateInput) (gs gs' : List Bool)
    (h : gs.Perm gs') :
    (semantics v { i with guards := gs }).runs = (semantics v { i with guards := gs' }).runs := by
  have hany : gs.any id = gs'.any id := by
    cases ha : gs.any id <;> cases hb : gs'.any id <;> try rfl
    · obtain ⟨x, hx, hxv⟩ := List.any_eq_true.mp hb
      have := List.any_eq_false.mp ha x (h.mem_iff.mpr hx); simp_all
    · obtain ⟨x, hx, hxv⟩ := List.any_eq_true.mp ha
      have := List.any_eq_false.mp hb x (h.mem_iff.mp hx); simp_all
  have hd : (decision { i with guards := gs }).1 = (decision { i with guards := gs' }).1 := by
    simp [decision]
  apply Bool.eq_iff_iff.mpr
  rw [runs_iff, runs_iff, hany, hd]

/-! ## Rule 2: no approval, no execution -/

theorem ask_needs_grant (v : Model.LookupTiming) (i : GateInput) (hask : i.pre = .ask)
    (hrun : (semantics v i).runs = true) :
    i.approval = some (.decided .allowed) ∧ i.hasAgent = true := by
  have ⟨_, _, hd, _⟩ := (runs_iff v i).mp hrun
  rcases i with ⟨tool, pre, approval, hasAgent, guards, abort, wrapper⟩
  subst hask
  cases approval with
  | none => simp [decision] at hd
  | some a =>
    cases a with
    | unavailable => cases hasAgent <;> cases abort <;> simp_all [decision]
    | decided d => cases d <;> cases hasAgent <;> cases abort <;> simp_all [decision]

theorem no_channel_denies (v : Model.LookupTiming) (i : GateInput) (hask : i.pre = .ask)
    (hnone : i.approval = none) : (semantics v i).runs = false := by
  cases hr : (semantics v i).runs
  · rfl
  · have := (ask_needs_grant v i hask hr).1
    simp_all

/-! ## Cancellation and unknown tools -/

theorem entry_abort_skips_everything (v : Model.LookupTiming) (i : GateInput) (h : i.abort = .entry) :
    semantics v i = ⟨false, false, 0, some .abortedBeforeDispatch⟩ := by
  simp [semantics, h]

theorem unknown_never_runs (v : Model.LookupTiming) (i : GateInput) (h : i.tool = .ghost) :
    (semantics v i).runs = false := by
  cases hr : (semantics v i).runs
  · rfl
  · have := ((runs_iff v i).mp hr).2.1
    simp_all

/-- Strict reading of Q1: nobody is asked to approve a tool that does not exist. -/
theorem strict_unknown_not_asked (i : GateInput) (h : i.tool = .ghost) :
    (semantics .strict i).asked = false := by
  unfold semantics
  split <;> simp_all

/-- A body that ran either succeeded or was cancelled after it started (R8c). -/
theorem ran_then_ok_or_aborted (v : Model.LookupTiming) (i : GateInput) (h : (semantics v i).runs = true) :
    (semantics v i).err = none ∨ (semantics v i).err = some .aborted := by
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (runs_iff v i).mp h
  rw [← firstDeny_none_iff] at h4
  rcases i with ⟨tool, pre, approval, hasAgent, guards, abort, wrapper⟩
  simp only at *
  subst h2 h5
  rcases hd : decision _ with ⟨d, asked⟩
  rw [hd] at h3; simp at h3; subst h3
  cases abort <;> cases v <;> simp_all [semantics, dispatch]

/-- Guards are never consulted beyond their number. -/
theorem guards_called_le (v : Model.LookupTiming) (i : GateInput) :
    (semantics v i).guardsCalled ≤ i.guards.length := by
  unfold semantics
  split
  · simp
  split
  · simp
  rcases decision i with ⟨d, asked⟩
  cases d with
  | deny e => simp
  | cancel => simp
  | allow =>
    simp only
    cases hf : firstDeny i.guards with
    | some k => simpa using firstDeny_le _ _ hf
    | none =>
      simp only
      split
      · simp
      · rcases dispatch i with ⟨r, e⟩; simp

/-- The first denying guard determines the recorded guard index. -/
def sharedRefinement : Smh.FnRefinement
    (Model.firstDenied) (firstDeny) where
  input := id
  output := id
  agrees := by
    intro x
    induction x with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [firstDeny, Model.firstDenied, ih]

/-- Scanning one more guard only installs its index if every prior guard passed. -/
theorem firstDeny_snoc (xs : List Bool) (v : Bool) :
    firstDeny (xs ++ [v]) = (firstDeny xs).or (if v then some xs.length else none) := by
  induction xs with
  | nil => cases v <;> rfl
  | cons head tail ih =>
    cases head <;> cases h : firstDeny tail <;> cases v <;> simp [firstDeny,ih,h]

def guardHistoryRefinement : Smh.Refinement (Model.historyFeed (α := Bool) []) Model.guardScan where
  state xs := (xs.length,firstDeny xs)
  event := some
  init := rfl
  step xs v := by simp [Model.historyFeed, Model.guardScan,firstDeny_snoc]

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e => .signal k (Model.SurfaceOp.guard e))) Model.guardScan :=
  Model.surfaceProjection k _ (fun s => (s.guards.length, firstDeny s.guards)) Model.SurfaceOp.guard rfl (by intro s d; simp [Model.surfaceStep,Model.guardScan,firstDeny_snoc])

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def guardsAcrossSession (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine Model.guardScan :=
  (Model.guardHistory k).trans guardHistoryRefinement

theorem guardHistoryRefinementInHost :
    Model.HostSubstitution (guardHistoryRefinement) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (guardsAcrossSession k)) :=
  Model.replayInHost _

theorem guardHistoryRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement guardHistoryRefinement (guardsAcrossSession k) (Model.guardInput k) :=
  Model.nativeAgreement _ _ _ (fun op => by simp [guardsAcrossSession,Smh.Refinement.trans,
    guardHistoryRefinement,Model.guardHistory])

theorem guard_feedback_reaches_journal (sid : Model.SessionId) (k : Model.CardOccurrence)
    (a : Model.ApprovalId) :
    let client := guardClient sid k a
    let run := Model.hostedComponent (Model.historyFeed (α := Bool) []) guardHistoryRefinement.state client some
    let setup : List Model.RoutedOp := [⟨sid,.declare k ⟨"tool",""⟩⟩,⟨sid,.ask k a⟩]
    ((run.run (setup ++ [⟨sid,.signal k (.guard false)⟩])).1 sid).asks a = some ⟨k,none⟩ ∧
    ((run.run (setup ++ [⟨sid,.signal k (.guard true)⟩])).1 sid).asks a = some ⟨k,some .rejected⟩ := by
  simp [guardClient,Model.hostedComponent,Smh.Machine.run,Smh.Machine.runFrom,guardHistoryRefinement,
        Model.historyFeed,Model.guardInput,Model.hostJournal,Model.putAt,Model.sessionStep,Model.insertRun,firstDeny]

end Unit1
