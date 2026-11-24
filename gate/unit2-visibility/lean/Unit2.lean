/-
Semantic model of tool visibility (unit 2): rules V1-V9 in ../RULES.md.

`semantics v` is what `smh check` runs and what the theorems are about.
`v` selects the reading of the two open questions:
* `chain` (default, V3 and V5 as written in the `view` JSDoc): B inherits A's
  registrations, and A's restrictions filter everything B inherits;
* `ownExempt` (Q5): A's restrictions filter only what A itself inherits, so a
  tool A registered reaches B subject to B's restrictions alone;
* `flat` (Q4, glossary): scoped registrations and restrictions do not reach
  a child scope at all.
-/
import Model
import Lean.Data.Json
import Smh

open Lean

namespace Unit2

inductive Variant where
  | chain | ownExempt | flat
  deriving DecidableEq, Repr

inductive Sc where
  | G | A | B
  deriving DecidableEq, Repr

inductive Nm where
  | x | y
  deriving DecidableEq, Repr

/-- `allow`: "none" is the empty list. -/
inductive AllowV where
  | none_ | x | y
  deriving DecidableEq, Repr

def Sc.str : Sc → String
  | .G => "G" | .A => "A" | .B => "B"

def Nm.str : Nm → String
  | .x => "x" | .y => "y"

instance : FromJson Sc where
  fromJson? j := do
    match ← j.getStr? with
    | "G" => pure .G | "A" => pure .A | "B" => pure .B
    | s => throw s!"bad scope {s}"

instance : FromJson Nm where
  fromJson? j := do
    match ← j.getStr? with
    | "x" => pure .x | "y" => pure .y
    | s => throw s!"bad name {s}"

instance : FromJson AllowV where
  fromJson? j := do
    match ← j.getStr? with
    | "none" => pure .none_ | "x" => pure .x | "y" => pure .y
    | s => throw s!"bad allow {s}"

inductive Op where
  | reg (sc : Sc) (nm : Nm)
  | restrict (sc : Sc) (allow : Option AllowV) (deny : Option Nm)
  | undo (step : Nat)
  | snap
  | rereg (step : Nat)
  | close
  deriving DecidableEq, Repr

instance : FromJson Op where
  fromJson? j := do
    match ← (← j.getObjVal? "op").getStr? with
    | "reg" => return .reg (← fromJson? (← j.getObjVal? "scope")) (← fromJson? (← j.getObjVal? "name"))
    | "restrict" =>
      let allow ← match j.getObjValD "allow" with
        | .null => pure none
        | a => some <$> fromJson? a
      let deny ← match j.getObjValD "deny" with
        | .null => pure none
        | d => some <$> fromJson? d
      return .restrict (← fromJson? (← j.getObjVal? "scope")) allow deny
    | "undo" => return .undo (← fromJson? (← j.getObjVal? "step"))
    | "snap" => return .snap
    | "rereg" => return .rereg (← fromJson? (← j.getObjVal? "step"))
    | "close" => return .close
    | s => throw s!"bad op {s}"

structure VisibilityInput where
  steps : List Op
  deriving FromJson

/-- A live registration: its layer, name, the step that made it (its
identity), and the step that built its definition object (its label). -/
structure Reg where
  sc : Sc
  nm : Nm
  id : Nat
  defId : Nat
  deriving DecidableEq, Repr

/-- A live restriction. `allow = none` admits every name. -/
structure Rst where
  sc : Sc
  allow : Option (List Nm)
  deny : List Nm
  id : Nat
  deriving DecidableEq, Repr

structure St where
  regs : List Reg := []
  rsts : List Rst := []
  /-- The snapshot taken by the last `snap`: each admitted name and its registration. -/
  snap : Option (List (Nm × Reg)) := none
  /-- The last snapshot was disposed. -/
  closed : Bool := false
  /-- Definition objects built by `reg` steps, by step index. -/
  built : List (Nat × Sc × Nm) := []

def Rst.admits (r : Rst) (n : Nm) : Bool :=
  (match r.allow with | none => true | some l => l.contains n) && !r.deny.contains n

/-- The registration of `n` in exactly layer `sc`. -/
def lookup (s : St) (sc : Sc) (n : Nm) : Option Reg :=
  s.regs.find? (fun r => r.sc == sc && r.nm == n)

/-- Every restriction placed in exactly scope `sc` admits `n`. -/
def allAdmit (s : St) (sc : Sc) (n : Nm) : Bool :=
  (s.rsts.filter (·.sc == sc)).all (·.admits n)

def guardOpt (b : Bool) (o : Option Reg) : Option Reg := if b then o else none

/-- V2, V3, V5, V7: the registration scope `sc` sees under name `n`. -/
def visible (v : Variant) (s : St) : Sc → Nm → Option Reg
  | .G, n => lookup s .G n
  | .A, n => (lookup s .A n).or (guardOpt (allAdmit s .A n) (lookup s .G n))
  | .B, n => (lookup s .B n).or <|
    match v with
    | .chain => guardOpt (allAdmit s .A n && allAdmit s .B n) ((lookup s .A n).or (lookup s .G n))
    | .ownExempt =>
      match lookup s .A n with
      | some r => guardOpt (allAdmit s .B n) (some r)
      | none => guardOpt (allAdmit s .A n && allAdmit s .B n) (lookup s .G n)
    | .flat => guardOpt (allAdmit s .B n) (lookup s .G n)

/-- V4: the names a restriction in `sc` may name (inherited, before restrictions). -/
def restrictable (v : Variant) (s : St) (sc : Sc) (n : Nm) : Bool :=
  match sc, v with
  | .B, .flat => (lookup s .G n).isSome
  | .B, _ => (lookup s .A n).isSome || (lookup s .G n).isSome
  | _, _ => (lookup s .G n).isSome

def allowList : AllowV → List Nm
  | .none_ => [] | .x => [.x] | .y => [.y]

def allNames : List Nm := [.x, .y]

/-- One step at index `i`: the new state and the step's error code. -/
def step (v : Variant) (s : St) (i : Nat) : Op → St × Option String
  | .reg sc n =>
    let s := { s with built := s.built ++ [(i, sc, n)] }
    if (lookup s sc n).isSome then (s, some "duplicate")
    else ({ s with regs := s.regs ++ [⟨sc, n, i, i⟩] }, none)
  | .rereg k =>
    match s.built.lookup k with
    | none => (s, none)  -- forbidden by the precondition
    | some (sc, n) =>
      if (lookup s sc n).isSome then (s, some "duplicate")
      else ({ s with regs := s.regs ++ [⟨sc, n, i, k⟩] }, none)
  | .close => ({ s with closed := s.snap.isSome || s.closed }, none)
  | .restrict sc allow deny =>
    let names := (allow.map allowList).getD [] ++ deny.toList
    if sc == .G then (s, some "global")
    else if allow.isNone && deny.isNone then (s, some "empty")
    else if !names.all (restrictable v s sc) then (s, some "unknown")
    else ({ s with rsts := s.rsts ++ [⟨sc, allow.map allowList, deny.toList, i⟩] }, none)
  | .undo k => ({ s with regs := s.regs.filter (·.id != k), rsts := s.rsts.filter (·.id != k) }, none)
  | .snap => ({ s with snap := some (allNames.filterMap fun n => (visible v s .B n).map (n, ·)), closed := false }, none)

/-- V9: the snapshot's `view(B)`: admitted and still the same visible registration. -/
def snapView (v : Variant) (s : St) (adm : List (Nm × Reg)) (n : Nm) : Option Reg :=
  match adm.lookup n with
  | some r => if visible v s .B n == some r then some r else none
  | none => none

/-! VisibilityOutput -/

def Reg.label (r : Reg) : String := r.sc.str ++ toString r.defId

def labelJson : Option Reg → Json
  | none => Json.null
  | some r => Json.str r.label

def nameMap (f : Nm → Option Reg) : Json :=
  Json.mkObj (allNames.map fun n => (n.str, labelJson (f n)))

/-- V8: `get`, `executable` and `definitions` all read the visible set. -/
def viewJson (v : Variant) (s : St) (sc : Sc) : Json :=
  let defs := (allNames.filterMap (visible v s sc)).map Reg.label
  Json.mkObj [
    ("get", nameMap (visible v s sc)),
    ("exec", nameMap (visible v s sc)),
    ("defs", toJson (defs.mergeSort (fun a b => decide (a ≤ b)))),
  ]

def stateJson (v : Variant) (s : St) (err : Option String) : Json :=
  Json.mkObj [
    ("error", match err with | none => Json.null | some e => Json.str e),
    ("G", viewJson v s .G), ("A", viewJson v s .A), ("B", viewJson v s .B),
    ("snapB", match s.snap with
      | none => Json.null
      | some adm => nameMap (if s.closed then fun _ => none else snapView v s adm)),
    ("snapA", match s.snap with | none => Json.null | some _ => nameMap (fun _ => none)),
  ]

def replay (v : Variant) : St → Nat → List Op → List Json
  | _, _, [] => []
  | s, i, op :: rest =>
    let (s', err) := step v s i op
    stateJson v s' err :: replay v s' (i + 1) rest

structure VisibilityOutput where
  steps : List Json

instance : ToJson VisibilityOutput where
  toJson o := Json.mkObj [("steps", Json.arr o.steps.toArray)]

def semantics (v : Variant) (i : VisibilityInput) : VisibilityOutput := ⟨replay v {} 0 i.steps⟩

/-! Precondition: `undo k` names an earlier, successful, not yet undone
`reg`, `rereg` or `restrict`; `rereg k` names an earlier `reg`. The state is the model state, the step index, and the
ids of live effects. Under every variant the same steps succeed except
`restrict ... unknown`; the precondition uses `chain`. -/

def PState := St × Nat × List Nat

def allowed : PState → Op → Option String
  | (_, i, live), .undo k =>
    if k < i && live.contains k then none else some "undo of a step that has no live disposer"
  | (s, i, _), .rereg k =>
    if k < i && (s.built.lookup k).isSome then none else some "rereg of a step that built no definition"
  | _, _ => none

def nextP : PState → Op → PState
  | (s, i, live), op =>
    let (s', err) := step .chain s i op
    let live' := match op, err with
      | .reg .., none | .restrict .., none | .rereg _, none => live ++ [i]
      | .undo k, _ => live.filter (· != k)
      | _, _ => live
    (s', i + 1, live')

def precondition (i : VisibilityInput) : Option Smh.Invalid :=
  Smh.firstForbidden (({} : St), 0, ([] : List Nat)) allowed nextP i.steps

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
