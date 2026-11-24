import Model
import Lean.Data.Json

open Lean
namespace Unit29

attribute [local simp] Model.childNotice

local instance : FromJson Model.InvocationKey := ⟨Model.decodeInvocationKey "session"⟩

abbrev Children := Model.InvocationKey → Model.ChildPhase

def requestStop (s : Children) (target : Model.InvocationKey) : Children := fun k =>
  if k = target ∧ s k = .running then .stopping else s k

def finish (s : Children) (owner : Model.InvocationKey) (value : String) : Children := fun k =>
  if k ≠ owner then s k else
    match s k with
    | .running => .completed value
    | .stopping => .aborted
    | p => p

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


def notice (k : Model.InvocationKey) := Model.childNotice k.sessionId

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

abbrev ChildAudit := Model.ToolAudit Model.InvocationKey

structure Child where
  parent : Model.SessionId
  call : Model.InvocationKey
  valueReturned : String
  abortedAtReturn : Bool
  audit : ChildAudit
  modelResults : List ChildAudit
  turnEnd : Model.TurnEndKind
  deriving FromJson

structure SiblingStopObservation where
  parent : Model.SessionId
  target : Child
  sibling : Child
  abortSignals : List Model.InvocationKey
  returns : List Model.InvocationKey
  diskNotices : List Model.ChildNotice
  modelNotices : List Model.ChildNotice
  deriving FromJson

structure SiblingSchedule where
  lateFirst : Bool
  targetLabel : String
  deriving FromJson

def verdict (i : SiblingSchedule) (o : SiblingStopObservation) : Bool := Id.run do
  let a := o.target.call
  let b := o.sibling.call
  let late := "VALUE_" ++ i.targetLabel ++ "_LATE"
  let ok := "VALUE_" ++ (if i.targetLabel = "ALPHA" then "BRAVO" else "ALPHA") ++ "_OK"
  let pending := requestStop (fun _ => .running) a
  let order := if i.lateFirst then [a,b] else [b,a]
  let ended := if i.lateFirst then finish (finish pending a late) b ok else finish (finish pending b ok) a late
  let notices := order.filterMap fun k => notice k (ended k)
  let accepted : ChildAudit := ⟨b, false, none, [ok]⟩
  return decide (i.targetLabel ∈ ["ALPHA","BRAVO"] ∧ a.sessionId ≠ b.sessionId ∧
    a.callId = ⟨"unit29-same"⟩ ∧ b.callId = a.callId ∧
    o.target.parent = o.parent ∧ o.sibling.parent = o.parent ∧ a.sessionId ≠ o.parent ∧ b.sessionId ≠ o.parent ∧
    o.abortSignals = [a] ∧ o.returns = order ∧
    o.target.abortedAtReturn = true ∧ o.target.valueReturned = late ∧
    o.sibling.abortedAtReturn = false ∧ o.sibling.valueReturned = ok ∧
    o.target.audit = ⟨a, true, some "ABORTED", []⟩ ∧ o.target.modelResults = [] ∧ o.target.turnEnd = "aborted" ∧
    o.sibling.audit = accepted ∧ o.sibling.modelResults = [accepted] ∧ o.sibling.turnEnd = "completed" ∧
    o.diskNotices = notices ∧ o.modelNotices = notices)

def judge (i : SiblingSchedule) (o : SiblingStopObservation) : Option String :=
  if verdict i o then none else some "signal, late return, session audit, or settlement ownership mismatch"
def predict (s : SiblingSchedule) : List Model.ChildNotice :=
  let other := if s.targetLabel == "ALPHA" then "BRAVO" else "ALPHA"
  let a : Model.InvocationKey := ⟨⟨s.targetLabel⟩,⟨"unit29-same"⟩⟩
  let b : Model.InvocationKey := ⟨⟨other⟩,⟨"unit29-same"⟩⟩
  let pending := requestStop (fun _ => .running) a
  let order := if s.lateFirst then [a,b] else [b,a]
  let final := order.foldl (fun state k =>
    finish state k ("VALUE_" ++ k.sessionId.raw ++ (if k == a then "_LATE" else "_OK"))) pending
  order.filterMap fun k => notice k (final k)

inductive SiblingAction | stop | finish
  deriving FromJson
structure SiblingOp where
  label : String
  action : SiblingAction
  value : String
  deriving FromJson

/-- Both executions are already in their tool bodies. Public results are
    projected once drain finishes, including the owner of each aborted call. -/
def siblingSteps (ops : List SiblingOp) : List (List Model.ChildNotice) :=
  go (fun _ => .running) [] ops
where
  go (s : Children) (completed : List Model.ChildNotice) : List SiblingOp → List (List Model.ChildNotice)
    | [] => []
    | e :: rest =>
      let k : Model.InvocationKey := ⟨⟨e.label⟩,⟨"shared"⟩⟩
      let next := match e.action with
        | .stop => requestStop s k
        | .finish => finish s k e.value
      let notices := if (notice k (s k)).isSome then completed else completed ++ (notice k (next k)).toList
      notices :: go next notices rest

def laneSteps (s : SiblingSchedule) : List Json :=
  let order := predict s
  ([(0,false),(0,true),(1,true),(2,true)] : List (Nat × Bool)).map fun (n, stopping) =>
    let notified := order.take n
    let lane := fun (label : String) =>
      let own := notified.filter (fun x => x.sender == ⟨label⟩)
      Json.mkObj [("starts",toJson ["unit29-same"]), ("results",toJson (own.map fun _ => "unit29-same")),
        ("values",toJson (own.flatMap Model.ChildNotice.values))]
    Json.mkObj [("lanes",toJson (["ALPHA","BRAVO"].map lane)), ("notices",toJson notified),
      ("signals",toJson (if stopping then [s.targetLabel] else []))]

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

inductive ChildOp | stop (k : Model.InvocationKey) | finish (k : Model.InvocationKey) (value : String)

def childMachine (initial : Children) : Smh.Machine Children ChildOp where
  init := initial
  step s
    | .stop k => requestStop s k
    | .finish k v => finish s k v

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
