import Lean.Data.Json
open Lean
namespace Unit31

structure Call where
  seq : Nat
  turn : Nat
  step : Nat
  id : String
  name : String
  arg : String
  deriving FromJson, DecidableEq

structure Payload where
  id : String
  failed : Bool
  values : List String
  deriving FromJson, DecidableEq

structure Result where
  seq : Nat
  turn : Nat
  step : Nat
  sources : List Nat
  payload : Payload
  deriving FromJson, DecidableEq

/-- Use the durable source edge within one session. The model-supplied ID may repeat. -/
def owner (calls : List Call) (sources : List Nat) : Option Call :=
  match sources with
  | [seq] => calls.find? (fun c => c.seq == seq)
  | _ => none

theorem two_calls_have_distinct_owners (a b : Call) (different : a.seq ≠ b.seq) :
    owner [a,b] [a.seq] = some a ∧ owner [a,b] [b.seq] = some b := by
  simp [owner, different]

structure Card where
  turn : Nat
  name : String
  state : String
  id : String
  values : List String
  deriving FromJson, DecidableEq

def card (c : Call) (p : Payload) : Card :=
  ⟨c.turn, c.name, if p.failed then "error" else "ok", c.id, p.values⟩

def cardsFor (calls : List Call) (results : List Result) : List Card :=
  results.filterMap (fun r => (owner calls r.sources).map (fun c => card c r.payload))

theorem render_both_occurrences (a b : Call) (r s : Result) (different : a.seq ≠ b.seq)
    (hr : r.sources = [a.seq]) (hs : s.sources = [b.seq]) :
    cardsFor [a,b] [r,s] = [card a r.payload, card b s.payload] := by
  obtain ⟨ha,hb⟩ := two_calls_have_distinct_owners a b different
  simp [cardsFor, hr, hs, ha, hb]

theorem turn_and_id_cannot_identify_occurrence (a b : Call)
    (ht : a.turn = b.turn) (hi : a.id = b.id) (different : a.seq ≠ b.seq) :
    ¬ ∃ lookup : Nat × String → Nat, lookup (a.turn,a.id) = a.seq ∧ lookup (b.turn,b.id) = b.seq := by
  rintro ⟨_, ha, hb⟩
  rw [ht, hi] at ha
  exact different (ha.symm.trans hb)

/-- Only the outstanding-ID rule of the v4 reader, on otherwise valid fixture histories. -/
structure Action where
  advertise : Bool
  id : String
  deriving FromJson, DecidableEq

def replayable (pending : List String) : List Action → Bool
  | [] => pending.isEmpty
  | e :: rest =>
    if e.advertise then !pending.contains e.id && replayable (e.id :: pending) rest
    else pending.contains e.id && replayable (pending.erase e.id) rest

theorem duplicate_while_outstanding (id : String) (tail : List Action) :
    replayable [] (⟨true,id⟩ :: ⟨true,id⟩ :: tail) = false := by simp [replayable]

theorem reuse_after_settlement (id : String) :
    replayable [] [⟨true,id⟩, ⟨false,id⟩, ⟨true,id⟩, ⟨false,id⟩] = true := by simp [replayable]

/-- Reject an ambiguous assistant batch atomically, before it becomes visible history. -/
structure Admission where
  dispatch : List String
  history : List Action
  deriving DecidableEq

def admit (history : List Action) (ids : List String) : Admission :=
  if ids.Nodup then ⟨ids, history ++ ids.map (fun id => ⟨true,id⟩)⟩ else ⟨[],history⟩

theorem duplicate_batch_runs_nothing (history : List Action) (ids : List String) (h : ¬ids.Nodup) :
    (admit history ids).dispatch = [] := by simp [admit, h]

theorem rejected_batch_preserves_readable_history (history : List Action) (ids : List String)
    (bad : ¬ids.Nodup) (valid : replayable [] history = true) :
    (admit history ids).history = history ∧ replayable [] (admit history ids).history = true := by
  simp [admit, bad, valid]

theorem distinct_batch_keeps_dispatch_order (history : List Action) (ids : List String) (h : ids.Nodup) :
    (admit history ids).dispatch = ids := by simp [admit, h]

def stepKey (turn step : Nat) (id : String) := (turn, step, id)

/-- A per-session chat index. A result updates only its own step and call ID. -/
def writeResult (before : Nat × Nat × String → Option Payload) (r : Result) :=
  fun key => if key = stepKey r.turn r.step r.payload.id then some r.payload else before key

def chatCards (calls : List Call) (results : List Result) : List Card :=
  let index := results.foldl writeResult (fun _ => none)
  calls.filterMap (fun c => (index (stepKey c.turn c.step c.id)).map (card c))

theorem step_reuse_renders_own_results (a b : Call) (r s : Result) (steps : a.step ≠ b.step)
    (hr : (r.turn, r.step, r.payload.id) = (a.turn, a.step, a.id))
    (hs : (s.turn, s.step, s.payload.id) = (b.turn, b.step, b.id)) :
    chatCards [a,b] [r,s] = [card a r.payload, card b s.payload] := by
  simp [chatCards, writeResult, stepKey, hr, hs, steps]

structure Rejection where
  attempts : List (List String)
  advertised : List String
  dispatched : List String
  results : List String
  terminal : String
  readable : Bool
  deriving FromJson

def judgeRejection (ids : List String) (o : Rejection) : Option String := Id.run do
  if ids.Nodup then return some "fixture must contain a repeated ID"
  let plan := admit [] ids
  if o.attempts ≠ [ids] then return some "rejected attempt evidence"
  if o.advertised ≠ plan.history.map Action.id || o.dispatched ≠ plan.dispatch || !o.results.isEmpty then
    return some "rejected batch reached history or execution"
  if o.terminal ≠ "INVALID_RESPONSE" || !o.readable then return some "rejection not durably readable"
  return none

inductive Surface | runtime | formatRule | readback | live | reload deriving FromJson
structure Scenario where
  reuse : Bool
  splitSteps : Bool
  surface : Surface
  deriving FromJson

structure Observation where
  calls : List Call
  audit : List Result
  model : List Payload
  shown : List Card
  actions : List Action
  readable : Bool
  reloaded : List Card
  deriving FromJson

def judge (s : Scenario) (o : Observation) : Option String := Id.run do
  let [a,b] := o.calls | return some "call count"
  let [r,t] := o.audit | return some "result count"
  let idA := "unit31-first"
  let idB := if s.reuse then idA else "unit31-second"
  let first : Payload := ⟨idA,false,["RESULT_ALPHA"]⟩
  let second : Payload := ⟨idB,true,["RESULT_BETA"]⟩
  if a.id ≠ idA || b.id ≠ idB || a.name ≠ "unit31_probe" || b.name ≠ a.name
    || a.arg ≠ "ARG_ALPHA" || b.arg ≠ "ARG_BETA" || a.turn ≠ b.turn
    || b.step ≠ (if s.splitSteps then a.step + 1 else a.step) || a.seq ≥ b.seq then
    return some "wrong call identity or placement"
  if owner o.calls r.sources ≠ some a || owner o.calls t.sources ≠ some b
    || r.turn ≠ a.turn || t.turn ≠ b.turn || r.step ≠ a.step || t.step ≠ b.step
    || r.seq ≤ a.seq || t.seq ≤ b.seq || t.seq ≤ r.seq || r.payload ≠ first || t.payload ≠ second then
    return some "durable result attribution"
  if o.model ≠ [first,second] then return some "model result attribution"
  let actions : List Action := if s.splitSteps then [⟨true,a.id⟩,⟨false,a.id⟩,⟨true,b.id⟩,⟨false,b.id⟩]
    else [⟨true,a.id⟩,⟨true,b.id⟩,⟨false,a.id⟩,⟨false,b.id⟩]
  if o.actions ≠ actions then return some "advertisement and settlement order"
  let expected := cardsFor o.calls o.audit
  if (s.splitSteps || !s.reuse) && chatCards o.calls o.audit ≠ expected then return some "step key lost a result"
  match s.surface with
  | .runtime => return none
  | .formatRule => return if replayable [] o.actions = o.readable then none else some "v4 outstanding call IDs"
  | .readback => return if o.readable then none else some "durable history unreadable"
  | .live => return if o.shown = expected then none else some "live cards"
  | .reload => return if o.reloaded = expected then none else some "reloaded cards"
end Unit31
