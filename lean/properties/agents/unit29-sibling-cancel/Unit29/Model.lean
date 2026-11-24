import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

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

def notice (k : Model.InvocationKey) := Model.childNotice k.sessionId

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

inductive ChildOp | stop (k : Model.InvocationKey) | finish (k : Model.InvocationKey) (value : String)

def childMachine (initial : Children) : Smh.Machine Children ChildOp where
  init := initial
  step s
    | .stop k => requestStop s k
    | .finish k v => finish s k v

end Unit29
