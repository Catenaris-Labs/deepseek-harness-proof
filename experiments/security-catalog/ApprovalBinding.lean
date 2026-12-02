import Approval
import Replies

namespace HarnessSecurity.ApprovalBinding
open Approval Replies

/-- Opaque labels preserve same-object identity for the Agent, signal and token.
args is the value of a successful lossless argument snapshot. -/
structure Capture (α : Type) where
  agent : String
  signal : String
  tool : String
  callId : String
  token : Nat
  args : α
  deriving BEq

structure Reasons where
  text : Option String
  display : Option String

def host (c : Capture α) (r : Reasons) :=
  Pure.nativeApprovalHost c.agent c.tool c.callId c.signal (r.text.getD "") (r.display.getD "") r.text.isSome r.display.isSome

def wire (c : Capture α) (r : Reasons) :=
  Pure.nativeApprovalWire c.tool c.callId (r.text.getD "") (r.display.getD "") r.text.isSome r.display.isSome

def audit (requestId : String) (c : Capture α) (r : Reasons) :=
  Pure.nativeApprovalAudit requestId c.tool c.callId (r.text.getD "") r.text.isSome r.display.isSome

/-- With identical reasons, the three approval payloads cannot distinguish
arbitrary different argument values. The local token is also absent. -/
theorem approval_observations (requestId : String) (c : Capture α) (r : Reasons) (args : α) (t : Nat) :
    let other := {c with args,token := t}
    host c r = host other r ∧ wire c r = wire other r ∧ audit requestId c r = audit requestId other r := by
  exact ⟨rfl,rfl,rfl⟩

/-- Even the Host request, client request and audit fields together cannot
reconstruct arbitrary arguments at fixed identities and fixed presentation. -/
theorem no_argument_decoder (c : Capture α) (requestId : String) (r : Reasons)
    (x y : α) (different : x ≠ y) (decode : Array String → Array String → Array String → α) :
    ¬ ∀ args : α, let a := {c with args}
      decode (host a r) (wire a r) (audit requestId a r) = args := by
  intro all
  exact different ((all x).symm.trans (all y))

abbrev Registry (α : Type) := String → Option (Capture α)

/-- Finite UUID draw prefix. none means another draw is needed. -/
def reserve (registered : Registry α) (draws : List String) := draws.find? (fun k => (registered k).isNone)

def install (registered : Registry α) (id : String) (c : Capture α) : Registry α :=
  fun k => if k = id then some c else registered k

theorem register_fresh (reg : Registry α) (draws : List String) (id : String) (c : Capture α)
    (chosen : reserve reg draws = some id) :
    reg id = none ∧ install reg id c id = some c ∧
    ∀ k old, reg k = some old → install reg id c k = some old := by
  have free : (reg id).isNone := List.find?_some (p := fun k : String => (reg k).isNone) chosen
  have empty : reg id = none := Option.isNone_iff_eq_none.mp free
  refine ⟨empty,by simp [install],?_⟩
  intro k old present
  have distinct : k ≠ id := by rintro rfl; simp_all
  simp [install,distinct,present]

/-- One registered Web answerer, an ask gate, one native delegation, and the
captured name/arguments unchanged at the tool call. Other waterfall answerers
and invocations through other paths are outside this transition. -/
def bodyOn (c : Capture α) (q : Question) (st : Stages) : Option Answer → Option (Capture α)
  | some (.result raw) => if admitsBody "ask" {q with raw} st then some c else none
  | _ => none

def body (c : Capture α) (q : Question) (st : Stages) (id : String) (p : Pending) (w : Wire) (a : Answer) :=
  bodyOn c q st (step id p w a).2

private theorem result_iff (c out : Capture α) (q : Question) (st : Stages) (answer : Option Answer) :
    bodyOn c q st answer = some out ↔
    answer = some (.result "allowed-once") ∧ accepted {q with raw := "allowed-once"} ∧ runnable st ∧ c = out := by
  cases answer with
  | none => simp [bodyOn]
  | some a =>
    cases a with
    | next | rejected => simp [bodyOn]
    | result raw =>
      by_cases h : admitsBody "ask" {q with raw} st = true
      · have permit := (tool_body_iff "ask" {q with raw} st).mp h
        simp [accepted] at permit
        simp_all [bodyOn,accepted]
      · simp [bodyOn,h]
        intro value
        subst raw
        simp [tool_body_iff] at h
        tauto

theorem routed_body_iff (c out : Capture α) (q : Question) (st : Stages) (id : String) (p : Pending)
    (w : Wire) (a : Answer) :
    body c q st id p w a = some out ↔
      (w.aborted = false ∧ w.interactions = "answer" ∧ w.kind = "owner" ∧ w.streamOwner = some w.peer ∧
       id = w.eventId ∧ (∃ cs, p = some cs ∧ w.client ∈ cs) ∧ a = .result "allowed-once") ∧
      accepted {q with raw := "allowed-once"} ∧ runnable st ∧ c = out := by
  rw [body,result_iff,accepted_value_iff]

def bodies (c : Capture α) (q : Question) (st : Stages) (id : String) :
    List (Wire × Answer) → Pending → List (Capture α)
  | [], _ => []
  | (w,a)::rest, p =>
    let (remaining,out) := step id p w a
    (bodyOn c q st out).toList ++ bodies c q st id rest remaining

theorem once_per_registered_ask (c : Capture α) (q : Question) (st : Stages) (id : String)
    (xs : List (Wire × Answer)) (p : Pending) : (bodies c q st id xs p).length ≤ 1 := by
  have bounded : ∀ trace pending, (bodies c q st id trace pending).length ≤ completions id trace pending := by
    intro trace
    induction trace with
    | nil => simp [bodies,completions]
    | cons head rest ih =>
      intro pending
      rcases head with ⟨w,a⟩
      simp only [bodies,completions,List.length_append]
      apply Nat.add_le_add _ (ih _)
      cases h : (step id pending w a).2 with
      | none => simp [bodyOn]
      | some v => cases v <;> simp [bodyOn]
  exact (bounded xs p).trans ((one_completion_per_registration id xs p).trans (by split <;> decide))

end HarnessSecurity.ApprovalBinding
