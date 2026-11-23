import Lean.Data.Json

open Lean
namespace Unit29

structure Key where
  session : String
  callId : String
  deriving FromJson, DecidableEq

inductive Phase | running | stopping | aborted | completed (value : String)
  deriving DecidableEq
abbrev State := Key → Phase

def requestStop (s : State) (target : Key) : State := fun k =>
  if k = target ∧ s k = .running then .stopping else s k

def finish (s : State) (owner : Key) (value : String) : State := fun k =>
  if k ≠ owner then s k else
    match s k with
    | .running => .completed value
    | .stopping => .aborted
    | p => p

theorem stop_is_scoped (s : State) (a b : Key) (h : a.session ≠ b.session) :
    requestStop s a b = s b := by
  have hba : b ≠ a := fun e => h (congrArg Key.session e.symm)
  simp [requestStop, hba]

theorem late_value_is_discarded (s : State) (a : Key) (v : String) (h : s a = .running) :
    finish (requestStop s a) a v a = .aborted := by simp [finish, requestStop, h]

theorem finishes_commute (s : State) (a b : Key) (va vb : String) (h : a ≠ b) :
    finish (finish s a va) b vb = finish (finish s b vb) a va := by
  funext k
  by_cases ha : k = a <;> by_cases hb : k = b <;> simp_all [finish]

theorem sibling_completes_with_own_value (s : State) (a b : Key) (late ok : String)
    (h : a.session ≠ b.session) (hb : s b = .running) :
    finish (finish (requestStop s a) a late) b ok b = .completed ok := by
  have hba : b ≠ a := fun e => h (congrArg Key.session e.symm)
  simp [finish, requestStop, hba, hb]

structure Notice where
  sender : String
  reason : String
  values : List String
  deriving DecidableEq, FromJson, ToJson

def notice (k : Key) : Phase → Option Notice
  | .aborted => some ⟨k.session, "aborted", []⟩
  | .completed v => some ⟨k.session, "completed", [v]⟩
  | _ => none

theorem late_value_absent_from_notice (s : State) (k : Key) (v : String) (h : s k = .running) :
    notice k (finish (requestStop s k) k v k) = some ⟨k.session, "aborted", []⟩ := by
  rw [late_value_is_discarded _ _ _ h]; rfl

theorem both_schedules_report_only_sibling_value (a b : Key) (late ok : String)
    (h : a.session ≠ b.session) (lateFirst : Bool) :
    let pending := requestStop (fun _ => .running) a
    let finalState := if lateFirst then finish (finish pending a late) b ok else finish (finish pending b ok) a late
    notice a (finalState a) = some ⟨a.session, "aborted", []⟩ ∧
      notice b (finalState b) = some ⟨b.session, "completed", [ok]⟩ := by
  have hab : a ≠ b := fun e => h (congrArg Key.session e)
  cases lateFirst <;> simp [finish, requestStop, notice, hab, Ne.symm hab]

structure Audit where
  key : Key
  failed : Bool
  code : Option String
  values : List String
  deriving DecidableEq, FromJson

structure Child where
  parent : String
  call : Key
  valueReturned : String
  abortedAtReturn : Bool
  audit : Audit
  modelResults : List Audit
  turnEnd : String
  deriving FromJson

structure Observation where
  parent : String
  target : Child
  sibling : Child
  abortSignals : List Key
  returns : List Key
  diskNotices : List Notice
  modelNotices : List Notice
  deriving FromJson

structure Schedule where
  lateFirst : Bool
  targetLabel : String
  deriving FromJson

def verdict (i : Schedule) (o : Observation) : Bool := Id.run do
  let a := o.target.call
  let b := o.sibling.call
  let late := "VALUE_" ++ i.targetLabel ++ "_LATE"
  let ok := "VALUE_" ++ (if i.targetLabel = "ALPHA" then "BRAVO" else "ALPHA") ++ "_OK"
  let pending := requestStop (fun _ => .running) a
  let order := if i.lateFirst then [a,b] else [b,a]
  let ended := if i.lateFirst then finish (finish pending a late) b ok else finish (finish pending b ok) a late
  let notices := order.filterMap fun k => notice k (ended k)
  let accepted : Audit := ⟨b, false, none, [ok]⟩
  return decide (i.targetLabel ∈ ["ALPHA","BRAVO"] ∧ a.session ≠ b.session ∧
    a.callId = "unit29-same" ∧ b.callId = a.callId ∧
    o.target.parent = o.parent ∧ o.sibling.parent = o.parent ∧ a.session ≠ o.parent ∧ b.session ≠ o.parent ∧
    o.abortSignals = [a] ∧ o.returns = order ∧
    o.target.abortedAtReturn = true ∧ o.target.valueReturned = late ∧
    o.sibling.abortedAtReturn = false ∧ o.sibling.valueReturned = ok ∧
    o.target.audit = ⟨a, true, some "ABORTED", []⟩ ∧ o.target.modelResults = [] ∧ o.target.turnEnd = "aborted" ∧
    o.sibling.audit = accepted ∧ o.sibling.modelResults = [accepted] ∧ o.sibling.turnEnd = "completed" ∧
    o.diskNotices = notices ∧ o.modelNotices = notices)

def judge (i : Schedule) (o : Observation) : Option String :=
  if verdict i o then none else some "signal, late return, session audit, or settlement ownership mismatch"
def predict (s : Schedule) : List Notice :=
  let other := if s.targetLabel == "ALPHA" then "BRAVO" else "ALPHA"
  let a : Key := ⟨s.targetLabel,"unit29-same"⟩
  let b : Key := ⟨other,"unit29-same"⟩
  let pending := requestStop (fun _ => .running) a
  let order := if s.lateFirst then [a,b] else [b,a]
  let final := order.foldl (fun state k =>
    finish state k ("VALUE_" ++ k.session ++ (if k == a then "_LATE" else "_OK"))) pending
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
def siblingSteps (ops : List SiblingOp) : List (List Notice) :=
  go (fun _ => .running) [] ops
where
  go (s : State) (completed : List Notice) : List SiblingOp → List (List Notice)
    | [] => []
    | e :: rest =>
      let k : Key := ⟨e.label,"shared"⟩
      let next := match e.action with
        | .stop => requestStop s k
        | .finish => finish s k e.value
      let notices := if (notice k (s k)).isSome then completed else completed ++ (notice k (next k)).toList
      notices :: go next notices rest

def laneSteps (s : Schedule) : List Json :=
  let order := predict s
  ([(0,false),(0,true),(1,true),(2,true)] : List (Nat × Bool)).map fun (n, stopping) =>
    let notified := order.take n
    let lane := fun (label : String) =>
      let own := notified.filter (fun x => x.sender == label)
      Json.mkObj [("starts",toJson ["unit29-same"]), ("results",toJson (own.map fun _ => "unit29-same")),
        ("values",toJson (own.flatMap Notice.values))]
    Json.mkObj [("lanes",toJson (["ALPHA","BRAVO"].map lane)), ("notices",toJson notified),
      ("signals",toJson (if stopping then [s.targetLabel] else []))]

end Unit29
