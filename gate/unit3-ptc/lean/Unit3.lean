/-
Semantic model of tool calls under the PTC executor (unit 3): rules P1-P7 in
../RULES.md, on top of unit 1's gate (policy, approval, guards).

`semantics v` is what `smh check` runs and what the theorems are about.
`Model.LookupTiming.strict` (default): a call naming a tool that cannot execute (not
`run_code` at the root, or not executable for a sub-call) fails before any
policy, approval or guard. `Model.LookupTiming.late`: as unit 1 found (Q1), a call naming
no executable registration still passes policy, approval and guards first;
a visible tool that only the PTC presentation refuses is still refused first.
-/
import Model
import Lean.Data.Json
import Smh

open Lean

namespace Unit3


inductive Direct where
  | runCode | echo | ghost
  deriving DecidableEq, Repr

inductive PT where
  | echo | secret | ghost
  deriving DecidableEq, Repr

inductive Pre where
  | next | deny | ask
  deriving DecidableEq, Repr

inductive Mid where
  | none_ | hideEcho | shadowEcho | abort
  deriving DecidableEq, Repr

private def strEnum {α : Type} (table : List (String × α)) (j : Json) : Except String α := do
  let s ← j.getStr?
  match table.lookup s with
  | some a => pure a
  | none => throw s!"unexpected {s}"

instance : FromJson Direct := ⟨strEnum [("run_code", .runCode), ("echo", .echo), ("ghost", .ghost)]⟩
instance : FromJson PT := ⟨strEnum [("echo", .echo), ("secret", .secret), ("ghost", .ghost)]⟩
instance : FromJson Pre := ⟨strEnum [("next", .next), ("deny", .deny), ("ask", .ask)]⟩
instance : FromJson Mid := ⟨strEnum [("none", .none_), ("hideEcho", .hideEcho), ("shadowEcho", .shadowEcho), ("abort", .abort)]⟩

/-- `approval`: true is `allowed-once`, false is `rejected`. -/
structure PtcInput where
  direct : Direct
  program : List PT
  secretHidden : Bool
  preEcho : Pre
  preRunCode : Pre
  approval : Bool
  guardEcho : Bool
  midway : Mid

instance : FromJson PtcInput where
  fromJson? j := do
    return {
      direct := ← fromJson? (← j.getObjVal? "direct")
      program := ← fromJson? (← j.getObjVal? "program")
      secretHidden := ← fromJson? (← j.getObjVal? "secretHidden")
      preEcho := ← fromJson? (← j.getObjVal? "preEcho")
      preRunCode := ← fromJson? (← j.getObjVal? "preRunCode")
      approval := (← (← j.getObjVal? "approval").getStr?) == "allowed-once"
      guardEcho := ← fromJson? (← j.getObjVal? "guardEcho")
      midway := ← fromJson? (← j.getObjVal? "midway")
    }

/-- How one call through the gate ends. -/
inductive PtcGateOutcome where
  | ran
  | unknownTool
  | policyDenied
  | approvalRejected
  | guardDenied
  deriving DecidableEq, Repr

def PtcGateOutcome.code : PtcGateOutcome → Option String
  | .ran | .guardDenied => none
  | .unknownTool => some "UNKNOWN_TOOL"
  | .policyDenied => some "POLICY_DENIED"
  | .approvalRejected => some "APPROVAL_REJECTED"

/-- What the listeners saw, in order. -/
structure PtcTrace where
  policy : List String := []
  guard : List String := []
  asked : List String := []
  starts : List String := []
  settles : List (String × Option String) := []

def mark (name : String) (nested : Bool) : String := if nested then name ++ "*" else name

/-- The policy decision for a call name. -/
def decision (i : PtcInput) (name : String) : Pre :=
  if name == "echo" then i.preEcho else if name == "run_code" then i.preRunCode else .next

/-- Unit 1's gate (R1-R8) for one call that the executor did not refuse.
`executable` is whether a registration can run under this name. -/
def gate (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested executable : Bool) (t : PtcTrace) : PtcGateOutcome × PtcTrace :=
  if !executable && v == .strict then (.unknownTool, t) else
  let m := mark name nested
  let t := { t with policy := t.policy ++ [m] }
  let afterPolicy : Option PtcGateOutcome × PtcTrace :=
    match decision i name with
    | .deny => (some .policyDenied, t)
    | .ask =>
      let t := { t with asked := t.asked ++ [m] }
      if i.approval then (none, t) else (some .approvalRejected, t)
    | .next => (none, t)
  match afterPolicy with
  | (some o, t) => (o, t)
  | (none, t) =>
    let t := { t with guard := t.guard ++ [m] }
    if i.guardEcho && name == "echo" then (.guardDenied, t)
    else if !executable then (.unknownTool, t)
    else (.ran, t)

def PT.name : PT → String
  | .echo => "echo" | .secret => "secret" | .ghost => "ghost"

/-- P4: the program has a binding for the tool (built when the program starts). -/
def bound (i : PtcInput) : PT → Bool
  | .echo => true
  | .secret => !i.secretHidden
  | .ghost => false

structure Sub where
  status : String
  ran : Bool
  deriving DecidableEq, Repr

/-- One program call, given whether `echo` was restricted and whether the run
was aborted before it (P3-P7). -/
def sub (v : Model.LookupTiming) (i : PtcInput) (echoHidden aborted : Bool) (p : PT) (t : PtcTrace) : Sub × PtcTrace :=
  if !bound i p then (⟨"unbound", false⟩, t)
  else if aborted then (⟨"error", false⟩, t)
  else
    let t := { t with starts := t.starts ++ [p.name] }
    let executable := !(p == .echo && echoHidden)
    let (o, t) := gate v i p.name true executable t
    let t := { t with settles := t.settles ++ [(p.name, o.code)] }
    (if o == .ran then ⟨"ok", true⟩ else ⟨"error", false⟩, t)

/-- Run the program; `midway` acts before the call at index 1. -/
def runProgram (v : Model.LookupTiming) (i : PtcInput) : Nat → Bool → Bool → List PT → PtcTrace → List Sub × PtcTrace × Bool
  | _, _, aborted, [], t => ([], t, aborted)
  | k, echoHidden, aborted, p :: rest, t =>
    -- P5: a restriction or a same-name replacement ends the admitted registration.
    let echoHidden := echoHidden || (k == 1 && (i.midway == .hideEcho || i.midway == .shadowEcho))
    let aborted := aborted || (k == 1 && i.midway == .abort)
    let (s, t) := sub v i echoHidden aborted p t
    let (ss, t, a) := runProgram v i (k + 1) echoHidden aborted rest t
    (s :: ss, t, a)

structure PtcOutput extends Model.ToolResultStatus where
  programRan : Bool
  subs : List Sub
  trace : PtcTrace

instance : ToJson PtcOutput where
  toJson o := Json.mkObj [
    ("isError", toJson o.isError),
    ("code", match o.code with | none => Json.null | some c => Json.str c),
    ("programRan", toJson o.programRan),
    ("subs", Json.arr (o.subs.map fun s => Json.mkObj [("status", Json.str s.status), ("ran", toJson s.ran)]).toArray),
    ("policySaw", toJson o.trace.policy),
    ("guardSaw", toJson o.trace.guard),
    ("asked", toJson o.trace.asked),
    ("starts", toJson o.trace.starts),
    ("settles", Json.arr (o.trace.settles.map fun (n, c) =>
      Json.mkObj [("name", Json.str n), ("code", match c with | none => Json.null | some c => Json.str c)]).toArray),
  ]

def failed (o : PtcGateOutcome) (t : PtcTrace) : PtcOutput := ⟨⟨true, o.code⟩, false, [], t⟩

def semantics (v : Model.LookupTiming) (i : PtcInput) : PtcOutput :=
  match i.direct with
  -- P1: a visible tool other than `run_code` is refused by the executor before policy.
  | .echo => failed .unknownTool {}
  -- P1: a name with no registration; under `late` it passes the gate first.
  | .ghost => let (o, t) := gate v i "ghost" false false {}; failed o t
  -- P2: `run_code` passes the gate, then runs the program.
  | .runCode =>
    match gate v i "run_code" false true {} with
    | (.ran, t) =>
      let (subs, t, aborted) := runProgram v i 0 false false i.program t
      -- P7: a cancelled run reports `abort`, and `run_code` returns ABORTED.
      if aborted then ⟨⟨true, some "ABORTED"⟩, true, subs, t⟩ else ⟨⟨false, none⟩, true, subs, t⟩
    | (o, t) => failed o t

/-! Theorems -/

/-- P1: no call other than `run_code` starts a program. -/
theorem only_run_code_runs_programs (v : Model.LookupTiming) (i : PtcInput) (h : i.direct ≠ .runCode) :
    (semantics v i).programRan = false ∧ (semantics v i).isError = true := by
  cases hd : i.direct <;> simp_all [semantics, failed]

/-- P1 (strict): a direct call to another tool never reaches policy. -/
theorem strict_direct_not_seen (i : PtcInput) (h : i.direct ≠ .runCode) :
    (semantics .strict i).trace.policy = [] := by
  cases hd : i.direct <;> simp_all [semantics, failed, gate]

/-- A call with no executable registration never runs. -/
theorem gate_not_executable (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested : Bool) (t : PtcTrace) :
    (gate v i name nested false t).1 ≠ .ran := by
  unfold gate
  cases v <;> simp only [Bool.not_false, ne_eq, Bool.true_and, ↓reduceIte] <;>
    (try simp) <;> cases decision i name <;> cases i.approval <;> simp <;> split <;> simp

/-- P3: a call runs only if policy let it through, approval granted any ask,
and no guard denied it. -/
theorem gate_ran (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested ex : Bool) (t : PtcTrace)
    (h : (gate v i name nested ex t).1 = .ran) :
    ex = true ∧ decision i name ≠ .deny ∧ (decision i name = .ask → i.approval = true)
      ∧ ¬(i.guardEcho = true ∧ name = "echo") := by
  cases ex
  · exact absurd h (gate_not_executable v i name nested t)
  unfold gate at h
  refine ⟨rfl, ?_⟩
  cases hd : decision i name <;> cases ha : i.approval <;>
    cases hge : i.guardEcho <;> by_cases hn : name = "echo" <;> simp_all

/-- P3: a call that runs was seen by policy and by the guards. -/
theorem gate_ran_seen (v : Model.LookupTiming) (i : PtcInput) (name : String) (nested ex : Bool) (t : PtcTrace)
    (h : (gate v i name nested ex t).1 = .ran) :
    (gate v i name nested ex t).2.policy = t.policy ++ [mark name nested]
      ∧ (gate v i name nested ex t).2.guard = t.guard ++ [mark name nested] := by
  cases ex
  · exact absurd h (gate_not_executable v i name nested t)
  unfold gate at h ⊢
  cases hd : decision i name <;> cases ha : i.approval <;>
    cases hge : i.guardEcho <;> by_cases hn : name = "echo" <;> simp_all

/-- P4: a program call to a tool without a binding never runs and is never logged. -/
theorem unbound_never_runs (v : Model.LookupTiming) (i : PtcInput) (eh ab : Bool) (p : PT) (t : PtcTrace)
    (h : bound i p = false) : sub v i eh ab p t = (⟨"unbound", false⟩, t) := by
  simp [sub, h]

/-- P5: after `echo` is restricted, a program call to it never runs. -/
theorem hidden_echo_never_runs (v : Model.LookupTiming) (i : PtcInput) (ab : Bool) (t : PtcTrace) :
    (sub v i true ab .echo t).1.ran = false := by
  unfold sub
  simp only [bound, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · have := gate_not_executable v i PT.echo.name true
      { t with starts := t.starts ++ [PT.echo.name] }
    simp only [beq_self_eq_true, Bool.and_self, Bool.not_true]
    split <;> simp_all

/-- P7: after the run is aborted, a program call never runs and is never logged. -/
theorem aborted_never_runs (v : Model.LookupTiming) (i : PtcInput) (eh : Bool) (p : PT) (t : PtcTrace) :
    (sub v i eh true p t).1.ran = false ∧ (sub v i eh true p t).2 = t := by
  unfold sub
  by_cases hb : bound i p <;> simp [hb]

/-- Hidden tools have no callable binding inside the PTC program. -/
def sharedRefinement (i : PtcInput) : Smh.FnRefinement
    (fun p : Bool × Bool => Model.snapshotGate p.1 p.2 ()) (bound i) where
  input := fun t => match t with | .echo => (true,true) | .secret => (true,!i.secretHidden) | .ghost => (false,true)
  output := Option.isSome
  agrees := by
    intro x
    cases x <;> cases h : i.secretHidden <;> simp_all [bound, Model.snapshotGate, Model.acceptedValue]

/-- Registry revisions arriving after a PTC capture leave the program's bindings fixed. -/
def sessionBinding (k : Model.CardOccurrence) (t : PT) (i : PtcInput) :
    Smh.Refinement
      (Model.sessionProtocol
        (Model.sessionStep ({surfaces := fun _ => {definitions := fun name =>
          if name = "echo" ∨ (name = "secret" ∧ !i.secretHidden) then some 1 else none}} : Model.SessionState)
          (.signal k (.snapshot true)))
        (fun rev : Option Nat => .signal k (.registry t.name rev)))
      (⟨bound i t,fun visible (_ : Option Nat) => visible⟩ : Smh.Machine Bool _) where
  state s := ((s.surfaces k).captured.bind (fun lookup => lookup t.name)).isSome
  event := some
  init := by cases t <;> cases h : i.secretHidden <;> simp [Model.sessionProtocol,Model.sessionStep,
    Model.surfaceStep,Model.putAt,PT.name,bound,h]
  step s e := by simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt]

def nestedPolicy (k : Model.CardOccurrence) : Smh.Refinement
    (Model.inFlightProtocol k {} Model.SurfaceOp.grantLevel) (Model.orderedConsent ([0,1] : List Nat)) :=
  Model.consentProjection k {}

theorem missing_child_consent_prevents_perform (k : Model.CardOccurrence)
    (events : List (Model.GateEvent Nat))
    (missing : .answer 1 true ∉ events) :
    (((Model.inFlightProtocol k {} Model.SurfaceOp.grantLevel).run events).val.surfaces k).consent ≠ .performed := by
  have projected := (nestedPolicy k).run events
  change _ = (Model.orderedConsent [0,1]).run (events.filterMap some) at projected
  simp only [List.filterMap_some] at projected
  change (nestedPolicy k).state _ ≠ .performed
  rw [projected]
  exact Model.missing_level_blocks_write ([0,1] : List Nat) 1 (by simp) _ missing

/-- A nested program can acquire and release its tool snapshot repeatedly. -/
def bindingLifetime (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun take => .signal k (.snapshot take))) Model.snapshotLifetime :=
  Model.surfaceProjection k _ Model.CallSurface.snapshot Model.SurfaceOp.snapshot rfl (by intros; rfl)

theorem sessionBindingMixed (k : Model.CardOccurrence) (t : PT) (i : PtcInput) :
    (Model.surfaceSlice k).Tracks ((sessionBinding k t i).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

theorem nestedPolicyMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (nestedPolicy k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

theorem bindingLifetimeMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((bindingLifetime k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionBindingDecoder (k : Model.CardOccurrence) (t : PT) (i : PtcInput) : Model.DecoderFor (sessionBinding k t i) where
  read
    | .signal j (.registry nm val) => if j = k ∧ nm = t.name then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionBindingExecution (k : Model.CardOccurrence) (t : PT) (i : PtcInput) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionBinding k t i) (sessionBindingDecoder k t i)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionBinding k t i) (sessionBindingMixed k t i) (sessionBindingDecoder k t i)

private def nestedPolicyDecoder (k : Model.CardOccurrence) : Model.LiveDecoderFor (nestedPolicy k) where
  read
    | .signal j (.grantLevel val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def nestedPolicyExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (nestedPolicy k) (nestedPolicyDecoder k)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (nestedPolicy k) (nestedPolicyMixed k) (nestedPolicyDecoder k)

private def bindingLifetimeDecoder (k : Model.CardOccurrence) : Model.DecoderFor (bindingLifetime k) where
  read
    | .signal j (.snapshot val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def bindingLifetimeExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (bindingLifetime k) (bindingLifetimeDecoder k)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (bindingLifetime k) (bindingLifetimeMixed k) (bindingLifetimeDecoder k)

theorem sessionBindingInHost (k : Model.CardOccurrence) (t : PT) (i : PtcInput) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionBindingExecution k t i)) :=
  Model.replayInHost _

theorem nestedPolicyInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (nestedPolicyExecution k)) :=
  Model.replayInHost _

theorem bindingLifetimeInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (bindingLifetimeExecution k)) :=
  Model.replayInHost _

end Unit3
