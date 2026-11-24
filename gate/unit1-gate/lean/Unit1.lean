/-
Unit 1: one tool call through the DeepSeek Harness gate (upstream 2e39e70).

Written from `../RULES.md` (rules R1–R8 cite the upstream docs). The definition
`semantics` is what `smh check` runs (Main.lean) and what the theorems are
about. No `sorry`, `partial`, `implemented_by` or `extern`.

`Model.LookupTiming.strict` takes the strict reading of question Q1 (an unregistered tool
fails before any policy, approval or guard runs). `Model.LookupTiming.late` is the second
reading (it fails only when dispatch looks the tool up), as the code comment
says. All theorems except `strict_unknown_not_asked` hold for both.
-/
import Model
import Lean.Data.Json

open Lean

namespace Unit1

inductive GateTool | echo | ghost
  deriving DecidableEq, Repr
inductive Pre | next | allow | deny | cancel | ask
  deriving DecidableEq, Repr

inductive Abort | none | entry | pre | approval | wrapper | body | after
  deriving DecidableEq, Repr
inductive Wrapper | next | short
  deriving DecidableEq, Repr

private def enumOf {α : Type} (what : String) (table : List (String × α)) (j : Json) : Except String α := do
  let s ← j.getStr?
  match table.lookup s with
  | some a => pure a
  | none => throw s!"unknown {what} {s}"

instance : FromJson GateTool := ⟨enumOf "tool" [("echo", .echo), ("ghost", .ghost)]⟩
instance : FromJson Pre := ⟨enumOf "pre"
  [("next", .next), ("allow", .allow), ("deny", .deny), ("cancel", .cancel), ("ask", .ask)]⟩
instance : FromJson Model.ApprovalOutcome := ⟨enumOf "approval"
  [("allowed-once", .decided .allowed), ("rejected", .decided .rejected), ("cancelled", .decided .cancelled),
   ("unavailable", .unavailable)]⟩
instance : FromJson Abort := ⟨enumOf "abort"
  [("none", .none), ("entry", .entry), ("pre", .pre), ("approval", .approval),
   ("wrapper", .wrapper), ("body", .body), ("after", .after)]⟩
instance : FromJson Wrapper := ⟨enumOf "wrapper" [("next", .next), ("short", .short)]⟩

structure GateInput where
  tool : GateTool
  pre : Pre
  approval : Option Model.ApprovalOutcome
  hasAgent : Bool
  guards : List Bool
  abort : Abort
  wrapper : Wrapper
  deriving FromJson

/-- Approval denial codes (R4). -/
inductive ApprovalCode | rejected | cancelled | unavailable
  deriving DecidableEq, Repr

/-- The error a call ends with. `policyDenied` carries the identity the
    pre-execute stub attaches to its `deny` (R2). -/
inductive Err
  | abortedBeforeDispatch
  | aborted
  | unknownTool
  | policyDenied
  | approval (c : ApprovalCode)
  | guard (k : Nat)
  deriving DecidableEq, Repr

structure GateOutput where
  runs : Bool
  asked : Bool
  guardsCalled : Nat
  err : Option Err
  deriving DecidableEq, Repr

def Err.code : Err → Option String
  | .abortedBeforeDispatch => some "ABORTED_BEFORE_DISPATCH"
  | .aborted => some "ABORTED"
  | .unknownTool => some "UNKNOWN_TOOL"
  | .policyDenied => some "POLICY_DENIED"
  | .approval .rejected => some "APPROVAL_REJECTED"
  | .approval .cancelled => some "APPROVAL_CANCELLED"
  | .approval .unavailable => some "APPROVAL_UNAVAILABLE"
  | .guard _ => none

def Err.name : Err → Option String
  | .abortedBeforeDispatch | .aborted => some "AbortError"
  | .unknownTool => some "ToolNotFoundError"
  | .policyDenied => some "PolicyDenied"
  | .approval _ => some "ApprovalError"
  | .guard _ => none

def Err.deniedBy : Err → Option Nat
  | .guard k => some k
  | _ => none

instance : ToJson GateOutput where
  toJson o := Json.mkObj [
    ("runs", toJson o.runs),
    ("asked", toJson o.asked),
    ("guardsCalled", toJson o.guardsCalled),
    ("isError", toJson o.err.isSome),
    ("code", toJson (o.err.bind Err.code)),
    ("name", toJson (o.err.bind Err.name)),
    ("deniedBy", toJson (o.err.bind Err.deniedBy))]

/-- Index of the first denying guard (R5a). -/
def firstDeny : List Bool → Option Nat
  | [] => none
  | true :: _ => some 0
  | false :: t => (firstDeny t).map (· + 1)

/-- Pre-execute policy plus approval (R1–R4, R8b, R8d, R8e). -/
inductive Decision
  | allow
  | deny (e : Err)
  | cancel
  deriving DecidableEq, Repr

/-- The decision, and whether the approval answerer was consulted. -/
def decision (i : GateInput) : Decision × Bool :=
  match i.pre with
  | .next | .allow => (.allow, false)                      -- R1
  | .deny => (.deny .policyDenied, false)                  -- R2
  | .cancel => (.cancel, false)                            -- R3
  | .ask =>
    match i.approval with
    | none => (.deny (.approval .unavailable), false)       -- R4a
    | some a =>
      if i.hasAgent = false then (.deny (.approval .unavailable), false)   -- R4b
      -- R8e: a request whose signal is already aborted is not asked; R8b
      else if i.abort = .pre then (.cancel, false)
      -- R8e: cancellation while asking yields `cancelled`; the caller is cancelled: R8b
      else if i.abort = .approval then (.cancel, true)
      else match a with                                      -- R4c
        | .decided .allowed => (.allow, true)
        | .decided .rejected => (.deny (.approval .rejected), true)
        | .decided .cancelled => (.deny (.approval .cancelled), true)
        | .unavailable => (.deny (.approval .unavailable), true)

/-- After policy, approval and guards allowed the call (R6, R7, R8). -/
def dispatch (i : GateInput) : Bool × Option Err :=
  match i.wrapper with
  | .next =>
    if i.abort = .wrapper then (false, some .abortedBeforeDispatch)          -- R8b
    else if i.tool = .ghost then (false, some .unknownTool)                 -- R7
    -- R8c: cancelled in the body, or while the wrapper holds the body's result
    else (true, if i.abort = .body ∨ i.abort = .after then some .aborted else none)
  | .short =>
    if i.tool = .ghost then (false, some .unknownTool)                      -- R7 (code reading)
    else if i.abort = .wrapper ∨ i.abort = .after then (false, some .abortedBeforeDispatch)  -- R8b
    else (false, none)

def semantics (v : Model.LookupTiming) (i : GateInput) : GateOutput :=
  if i.abort = .entry then ⟨false, false, 0, some .abortedBeforeDispatch⟩   -- R8a
  else if v = .strict ∧ i.tool = .ghost then ⟨false, false, 0, some .unknownTool⟩  -- Q1 strict
  else
    let (d, asked) := decision i
    match d with
    | .deny e => ⟨false, asked, 0, some e⟩
    | .cancel => ⟨false, asked, 0, some .abortedBeforeDispatch⟩
    | .allow =>
      match firstDeny i.guards with
      | some k => ⟨false, asked, k + 1, some (.guard k)⟩                    -- R5, R8d
      | none =>
        if i.abort = .pre then ⟨false, asked, i.guards.length, some .abortedBeforeDispatch⟩
        else
          let (runs, err) := dispatch i
          ⟨runs, asked, i.guards.length, err⟩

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

/-- Deliberately wrong (R5 broken: an approved call skips the guards). Only
    for showing that the check fails; no theorem is about it. -/
def brokenSemantics (i : GateInput) : GateOutput :=
  if i.pre = .ask ∧ i.approval = some (.decided .allowed) then
    let o := semantics .late { i with guards := [] }
    { o with guardsCalled := 0 }
  else semantics .late i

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

/-- A client that settles a pending ask on the first guard denial. The
    example exercises feedback into the Host; stop/restart still take the
    ordinary hostJournal path. -/
def guardClient (sid : Model.SessionId) (k : Model.CardOccurrence) (a : Model.ApprovalId) :
    Model.HostClient (Nat × Option Nat) Bool where
  deliver _ _ e := if e.session = sid then (Model.guardInput k e.op).toList else []
  feedback h verdict e :=
    if e.session = sid ∧ (Model.guardInput k e.op).isSome ∧ verdict.2.isSome ∧
       (h sid).asks a = some ⟨k,none⟩ then [⟨sid,.answer a .rejected⟩] else []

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
