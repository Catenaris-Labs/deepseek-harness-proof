import StructuredCapture
import «ChildSettlementProgram.types»

namespace HarnessSecurity.ChildSettlement
open Pure

/-- The text and its nonemptiness are observed on JS strings. Other content
    blocks are opaque and remain available to lifecycle observers. -/
structure Block where
  kind : String
  text : String
  deriving DecidableEq, Repr

structure Report (α : Type) where
  reason : String
  output : List Block
  value : Option α
  diagnostic : Option String := none
  deriving DecidableEq, Repr

def errorReport : Report α := ⟨"error",[],none,none⟩

structure Identity where
  runId : String
  provider : String
  childId : String
  parentId : String
  root : Nat
  localChild : Bool
  deriving DecidableEq, Repr

structure Parent where
  active : Bool
  root : Nat
  closing : Bool
  status : String

/-- Registry lookup is by the last ancestor ID. Root numbers stand for object
    identities. Route denotes the attempted delivery; a throwing parent or a
    failure constructing a message is contained by notifySettlement. -/
def route (i : Identity) (accepted : Bool) (delivery : String) (live : String → Option Parent) :=
  if csSuppress accepted delivery then none else
    match live i.parentId with
    | none => none
    | some p => if csSkipParent true p.active (p.root == i.root) then none
      else some (if csInject p.closing then "inject" else csDelivery p.status)

theorem route_iff (i : Identity) (accepted : Bool) (delivery mode : String) (live : String → Option Parent) :
    route i accepted delivery live = some mode ↔
      accepted = true ∧ delivery ≠ "caller" ∧ ∃ p, live i.parentId = some p ∧
        p.active = true ∧ p.root = i.root ∧
        (if p.closing then "inject" else if p.status = "idle" then "queue" else "steer") = mode := by
  cases h : live i.parentId with
  | none => simp [route,csSuppress,h]
  | some p =>
    cases accepted <;> cases ha : p.active <;> by_cases hd : delivery = "caller" <;>
      by_cases hr : p.root = i.root <;> simp [route,csSuppress,csSkipParent,csInject,csDelivery,h,ha,hd,hr]
    rfl

def closingText (omitText : Bool) (r : Report α) : List Block :=
  if omitText then [] else r.output.filter (fun b => csKeepText b.kind (!b.text.isEmpty))

structure Notice (α : Type) where
  sender : String
  reason : String
  closing : List Block
  structured : Option α
  diagnostic : Option String
  deriving DecidableEq, Repr

/-- Logical fields of createSettlementMessage before structured serialization.
    This projection observes closing blocks separately from generated guidance. -/
def notice (i : Identity) (omitText : Bool) (r : Report α) : Notice α :=
  ⟨i.childId,r.reason,closingText (i.localChild && omitText) r,r.value,r.diagnostic⟩

structure EndInfo where
  identity : Identity
  reason : String
  lastAssistantMessage : Option (List Block)
  deriving DecidableEq, Repr

def endInfo (i : Identity) (r : Report α) : EndInfo :=
  ⟨i,r.reason,if r.output.isEmpty then none else some r.output⟩

structure Verdict (α ε : Type) where
  offered : Report α
  ended : EndInfo
  receipt : Except ε (Report α)
  teardownFailed : Bool

def settle (i : Identity) (read : Except ε (Report α)) (disposeFailed stepBusy turnBusy : Bool) : Verdict α ε :=
  let (r,problem) := match read with
    | .ok x => (x,none)
    | .error e => (errorReport,some e)
  let failed := problem.isSome || disposeFailed
  let offered := if csAdjust failed r.reason i.localChild stepBusy turnBusy then {r with reason := "error"} else r
  let terminal := if csPublishResult failed then offered else errorReport
  ⟨offered,endInfo i terminal,
    match problem with | none => .ok offered | some e => .error e, failed⟩

theorem receipt_rejected_iff (i : Identity) (read : Except ε (Report α)) (dispose a b : Bool) (e : ε) :
    (settle i read dispose a b).receipt = .error e ↔ read = .error e := by
  cases read <;> simp [settle]

theorem receipt_resolution (i : Identity) (read : Except ε (Report α)) (dispose a b : Bool) :
    (∃ r, (settle i read dispose a b).receipt = .ok r) ↔
      csResolve (match read with | .error _ => true | .ok _ => false) = true := by
  cases read <;> simp [settle,csResolve]

theorem end_on_failure (i : Identity) (read : Except ε (Report α)) (dispose a b : Bool)
    (h : (settle i read dispose a b).teardownFailed = true) :
    (settle i read dispose a b).ended = ⟨i,"error",none⟩ := by
  cases read with
  | error e => simp [settle,csPublishResult,endInfo,errorReport]
  | ok r =>
    have bad : dispose = true := by simpa [settle] using h
    simp [settle,bad,csPublishResult,endInfo,errorReport]

theorem success_views_agree (i : Identity) (r : Report α) (a b : Bool) :
    let v := settle (ε := ε) i (.ok r) false a b
    v.offered = r ∧ v.receipt = .ok r ∧ v.ended = endInfo i r ∧ v.teardownFailed = false := by
  simp [settle,csAdjust,csPublishResult]

/-- The receipt and parent use the collected result even if disposal failed;
    only the stop reason may be replaced. The end event has its own payload. -/
theorem collected_value_survives_cleanup (i : Identity) (r : Report α) (dispose a b omitText : Bool) :
    let v := settle (ε := ε) i (.ok r) dispose a b
    v.receipt = .ok v.offered ∧ (notice i omitText v.offered).structured = r.value ∧
      v.offered.output = r.output ∧ v.offered.diagnostic = r.diagnostic ∧
      v.offered.reason = (if dispose && (r.reason == "completed") && i.localChild && (a || b)
        then "error" else r.reason) := by
  simp only [settle,Option.isSome_none,Bool.false_or,notice,csAdjust]
  split <;> simp_all

theorem end_completed_iff (i : Identity) (read : Except ε (Report α)) (dispose a b : Bool) :
    (settle i read dispose a b).ended.reason = "completed" ↔
    dispose = false ∧ ∃ r, read = .ok r ∧ r.reason = "completed" := by
  cases read <;> cases dispose <;> simp [settle,csPublishResult,csAdjust,endInfo,errorReport]

theorem cleanup_only_disagreement (i : Identity) (r : Report α) (a b : Bool)
    (done : r.reason = "completed") (localRun : i.localChild = true) :
    let v := settle (ε := ε) i (.ok r) true a b
    v.ended.reason = "error" ∧ v.receipt = .ok v.offered ∧
      (v.offered.reason = "completed" ↔ a = false ∧ b = false) := by
  cases a <;> cases b <;> simp [settle,csAdjust,csPublishResult,endInfo,errorReport,done,localRun]

theorem notice_text_iff (i : Identity) (omitText : Bool) (r : Report α) (block : Block) :
    block ∈ (notice i omitText r).closing ↔
      ¬(i.localChild = true ∧ omitText = true) ∧ block ∈ r.output ∧
      block.kind = "text" ∧ block.text.isEmpty = false := by
  cases h : i.localChild <;> cases omitText <;> simp [notice,closingText,csKeepText,h]

def capturedReport (p : Nat → Option Nat) (es : List (StructuredCapture.Event α)) (stop : String)
    (output : List Block) : Report α :=
  let collected := StructuredCapture.finish (es.foldl (StructuredCapture.step p) {}) stop
  ⟨collected.1,output,collected.2,none⟩

theorem notice_value_origin (p : Nat → Option Nat) (es : List (StructuredCapture.Event α))
    (stop : String) (output : List Block) (i : Identity) (dispose a b omitText : Bool) (value : α)
    (published : (notice i omitText (settle (ε := ε) i (.ok (capturedReport p es stop output)) dispose a b).offered).structured = some value) :
    StructuredCapture.Origin p es.reverse value := by
  rw [(collected_value_survives_cleanup (ε := ε) ..).2.1] at published
  exact StructuredCapture.reported_value_origin p es stop value published

theorem receipt_value_origin (p : Nat → Option Nat) (es : List (StructuredCapture.Event α))
    (stop : String) (output : List Block) (i : Identity) (dispose a b : Bool) (r : Report α)
    (received : (settle (ε := ε) i (.ok (capturedReport p es stop output)) dispose a b).receipt = .ok r)
    (value : α) (field : r.value = some value) : StructuredCapture.Origin p es.reverse value := by
  have facts := collected_value_survives_cleanup (ε := ε) i (capturedReport p es stop output) dispose a b false
  rw [facts.1] at received
  cases received
  exact notice_value_origin (ε := ε) p es stop output i dispose a b false value field

/-- The closing promise is installed synchronously before invoking release.
    Each item is a request for this same activation, including reentry. -/
def starts (closing : Bool) : List Nat → List Nat
  | [] => []
  | k::ks => if csReuse closing then starts true ks else k :: starts true ks

private theorem already_closing (requests : List Nat) : starts true requests = [] := by
  induction requests with
  | nil => rfl
  | cons k ks ih => simpa [starts,csReuse] using ih

theorem close_starts_once (requests : List Nat) (closing : Bool) :
    starts closing requests = if closing then [] else requests.take 1 := by
  cases closing <;> cases requests <;> simp [starts,csReuse,already_closing]

end HarnessSecurity.ChildSettlement
