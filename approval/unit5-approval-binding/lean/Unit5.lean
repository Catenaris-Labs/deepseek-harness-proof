import Lean.Data.Json

open Lean

namespace Unit5

inductive Slot | a | b
  deriving DecidableEq, FromJson

inductive Placement | sameSession | differentSessions | sameCallId
  deriving FromJson

inductive Event | approve | deny | cancel
  deriving DecidableEq

inductive Status | pending | approved | denied | cancelled
  deriving DecidableEq

inductive Plan | approveThenCancel | denyThenCancel | cancelThenApprove | cancelThenDeny
  deriving FromJson

def Plan.event (plan : Plan) (second : Bool) : Event :=
  match plan, second with
  | .approveThenCancel, false | .cancelThenApprove, true => .approve
  | .denyThenCancel, false | .cancelThenDeny, true => .deny
  | _, _ => .cancel

inductive Schedule | aabb | abab | abba | baab | baba | bbaa
  deriving FromJson

def Schedule.events : Schedule → List (Slot × Bool) :=
  let a₁ := (Slot.a, false)
  let a₂ := (Slot.a, true)
  let b₁ := (Slot.b, false)
  let b₂ := (Slot.b, true)
  fun
    | .aabb => [a₁, a₂, b₁, b₂]
    | .abab => [a₁, b₁, a₂, b₂]
    | .abba => [a₁, b₁, b₂, a₂]
    | .baab => [b₁, a₁, a₂, b₂]
    | .baba => [b₁, a₁, b₂, a₂]
    | .bbaa => [b₁, b₂, a₁, a₂]

structure Input where
  placement : Placement
  first : Slot
  planA : Plan
  planB : Plan
  schedule : Schedule
  deriving FromJson

abbrev State := Slot → Status

def advance (status : Status) (event : Event) : Status :=
  match status, event with
  | .pending, .approve => .approved
  | .pending, .deny => .denied
  | .pending, .cancel => .cancelled
  | state, _ => state

def step (s : State) (action : Slot × Event) : State :=
  fun slot => if slot = action.1 then advance (s slot) action.2 else s slot

def replay (s : State) : List (Slot × Event) → List State
  | [] => [s]
  | action :: rest => s :: replay (step s action) rest

/-- One request's event has no effect on the other request. -/
theorem step_other (s : State) (slot target : Slot) (event : Event) (h : slot ≠ target) :
    step s (target, event) slot = s slot := by
  simp [step, h]

/-- An event for a terminal request cannot change its outcome. -/
theorem step_terminal (s : State) (slot : Slot) (action : Slot × Event)
    (h : s slot ≠ .pending) : step s action slot = s slot := by
  unfold step
  split
  · cases hs : s slot <;> cases action.2 <;> simp_all [advance]
  · rfl

/-- A terminal decision remains unchanged at every observation in a continuation. -/
theorem replay_terminal (s : State) (slot : Slot) (actions : List (Slot × Event))
    (h : s slot ≠ .pending) :
    ∀ state ∈ replay s actions, state slot = s slot := by
  induction actions generalizing s with
  | nil => simp [replay]
  | cons action rest ih =>
    intro state hs
    simp only [replay, List.mem_cons] at hs
    rcases hs with rfl | hs
    · rfl
    · have stable := step_terminal s slot action h
      exact (ih (step s action) (by simpa only [stable] using h) state hs).trans stable

/-- Cancellation before a decision cannot be undone by any later events. -/
theorem cancelled_stays_cancelled (s : State) (slot : Slot) (actions : List (Slot × Event))
    (h : s slot = .pending) :
    ∀ state ∈ replay (step s (slot, .cancel)) actions, state slot = .cancelled := by
  have stopped : step s (slot, .cancel) slot = .cancelled := by simp [step, h, advance]
  intro state hs
  exact (replay_terminal _ slot actions (by simp [stopped]) state hs).trans stopped

/-- Every new approval comes from an approve event for that exact slot. -/
theorem approval_origin (s : State) (slot : Slot) (action : Slot × Event)
    (before : s slot ≠ .approved) (after : step s action slot = .approved) :
    action = (slot, .approve) := by
  rcases action with ⟨target, event⟩
  by_cases ht : slot = target
  · subst target
    cases hs : s slot <;> cases event <;> simp_all [step, advance]
  · exact False.elim (before (by simpa [step, ht] using after))

/-- Without its own grant, a request is never approved anywhere in the trace. -/
theorem replay_no_ungranted_approval (s : State) (slot : Slot) (actions : List (Slot × Event))
    (before : s slot ≠ .approved) (noGrant : (slot, .approve) ∉ actions) :
    ∀ state ∈ replay s actions, state slot ≠ .approved := by
  induction actions generalizing s with
  | nil => simpa [replay] using before
  | cons action rest ih =>
    intro state hs
    simp only [replay, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact before
    · have stepDenied : step s action slot ≠ .approved := by
        intro approved
        have origin := approval_origin s slot action before approved
        exact noGrant (List.mem_cons.mpr (Or.inl origin.symm))
      exact ih (step s action) stepDenied (fun h => noGrant (List.mem_cons.mpr (Or.inr h))) state hs

structure Request where
  sessionId : String
  callId : String
  toolName : String := "echo"
  deriving ToJson

def request (placement : Placement) : Slot → Request
  | .a => ⟨"session-a", "call-a", "echo"⟩
  | .b => match placement with
    | .sameSession => ⟨"session-a", "call-b", "echo"⟩
    | .differentSessions => ⟨"session-b", "call-b", "echo"⟩
    | .sameCallId => ⟨"session-b", "call-a", "echo"⟩

structure Execution where
  sessionId : String
  callId : String
  marker : String
  deriving ToJson

structure Observation where
  outcomes : List String
  result : String
  deriving ToJson

def observeCall : Status → Observation
  | .pending => ⟨[], "pending"⟩
  | .approved => ⟨["allowed-once"], "ok"⟩
  | .denied => ⟨["rejected"], "APPROVAL_REJECTED"⟩
  | .cancelled => ⟨["cancelled"], "ABORTED_BEFORE_DISPATCH"⟩

structure Snapshot where
  a : Observation
  b : Observation
  executions : List Execution
  deriving ToJson

def marker : Slot → String
  | .a => "a"
  | .b => "b"

def snapshot (placement : Placement) (s : State) : Snapshot :=
  let executions := [Slot.a, Slot.b].filterMap fun slot =>
    if s slot = .approved then
      let req := request placement slot
      some { sessionId := req.sessionId, callId := req.callId, marker := marker slot }
    else none
  ⟨observeCall (s .a), observeCall (s .b), executions⟩

/-- An execution observation always identifies a call that has its own grant. -/
theorem execution_requires_approval (placement : Placement) (s : State) (execution : Execution)
    (h : execution ∈ (snapshot placement s).executions) :
    ∃ slot, s slot = .approved ∧ execution.marker = marker slot := by
  simp only [snapshot, List.mem_filterMap] at h
  obtain ⟨slot, _, member⟩ := h
  by_cases approved : s slot = .approved
  · simp [approved] at member
    exact ⟨slot, approved, by rw [← member]⟩
  · simp [approved] at member

structure Output where
  requests : List Request
  asks : List Request
  steps : List Snapshot
  deriving ToJson

def semantics (i : Input) : Output :=
  let req := request i.placement
  let start := match i.first with
    | .a => [req .a, req .b]
    | .b => [req .b, req .a]
  let actions := i.schedule.events.map fun (slot, second) =>
    let plan := match slot with
      | .a => i.planA
      | .b => i.planB
    (slot, plan.event second)
  ⟨start, [req .a, req .b], (replay (fun _ => .pending) actions).map (snapshot i.placement)⟩

end Unit5
