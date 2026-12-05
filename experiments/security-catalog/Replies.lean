import Proofs

namespace HarnessSecurity.Replies
open Pure

/-- Peer and client numbers stand for JS object identity. streamOwner is the
peer of the active client returned by the wire clientId lookup. -/
structure Wire where
  kind : String
  interactions : String
  aborted : Bool
  streamOwner : Option Nat
  peer : Nat
  client : Nat
  eventId : String

inductive Answer
  | result (value : String)
  | rejected
  | next
  deriving DecidableEq, Repr

abbrev Pending := Option (List Nat)

def allowed (w : Wire) := !w.aborted && !replyInteractionDenied w.interactions &&
  !replyPrincipalDenied w.kind && w.streamOwner == some w.peer

/-- Observe one event lifetime. Independent event IDs use independent state.
Replies are already decoded. A terminal outcome retains its exact value. -/
def step (id : String) (pending : Pending) (w : Wire) (a : Answer) : Pending × Option Answer :=
  match pending with
  | none => (none,none)
  | some clients =>
    if allowed w && id == w.eventId && !dshIgnoreReply true (clients.contains w.client) then
      let remaining := clients.filter (· != w.client)
      match a with
      | .next => if remaining.isEmpty then (none,some .next) else (some remaining,none)
      | _ => (none,some a)
    else (some clients,none)

theorem accepted_value_iff (id v : String) (p : Pending) (w : Wire) (a : Answer) :
    (step id p w a).2 = some (.result v) ↔
      w.aborted = false ∧ w.interactions = "answer" ∧ w.kind = "owner" ∧
      w.streamOwner = some w.peer ∧ id = w.eventId ∧
      (∃ cs, p = some cs ∧ w.client ∈ cs) ∧ a = .result v := by
  cases p with
  | none => simp [step]
  | some cs =>
    by_cases h : allowed w && id == w.eventId && !dshIgnoreReply true (cs.contains w.client)
    · have g := h
      simp [allowed,replyInteractionDenied,replyPrincipalDenied,dshIgnoreReply,and_assoc] at g
      cases a <;> simp_all [step]
      split <;> simp
    · simp only [step,ite_eq_right h]
      simp [allowed,replyInteractionDenied,replyPrincipalDenied,dshIgnoreReply,and_assoc] at h
      simp
      tauto

def completions (id : String) : List (Wire × Answer) → Pending → Nat
  | [], _ => 0
  | (w,a)::xs, p =>
    let (rest,out) := step id p w a
    (if out.isSome then 1 else 0) + completions id xs rest

theorem reply_charge (id : String) (p : Pending) (w : Wire) (a : Answer) :
    (if (step id p w a).2.isSome then 1 else 0) +
    (if (step id p w a).1.isSome then 1 else 0) ≤ (if p.isSome then 1 else 0) := by
  cases p with
  | none => simp [step]
  | some cs =>
    by_cases h : allowed w && id == w.eventId && !dshIgnoreReply true (cs.contains w.client)
    · simp only [step,ite_eq_left h]
      cases a <;> try rfl
      cases e : (cs.filter (· != w.client)).isEmpty <;> rfl
    · simp only [step,ite_eq_right h]
      rfl

theorem one_completion_per_registration (id : String) (trace : List (Wire × Answer)) (p : Pending) :
    completions id trace p ≤ (if p.isSome then 1 else 0) := by
  induction trace generalizing p with
  | nil => simp [completions]
  | cons head tail ih =>
    rcases head with ⟨w,a⟩
    exact Nat.le_trans (Nat.add_le_add_left (ih (step id p w a).1) _) (reply_charge id p w a)

end HarnessSecurity.Replies
