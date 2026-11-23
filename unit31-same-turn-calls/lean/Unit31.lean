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

structure SplitScript where
  id : String
  firstTool : String
  secondTool : String
  firstArg : String
  secondArg : String
  firstValue : String
  secondStarted : Bool
  deriving FromJson

/-- Sequence numbers are symbolic positions in the model's private journal.
    The driver compares rendered values, never the Host's allocation against these numbers. -/
def scriptedPrefix (s : SplitScript) : List Call × List Call × Result :=
  let a : Call := ⟨0, 1, 1, s.id, s.firstTool, s.firstArg⟩
  let b : Call := ⟨3, 1, 2, s.id, s.secondTool, s.secondArg⟩
  let starts := [{a with seq := 1}] ++ (if s.secondStarted then [{b with seq := 4}] else [])
  ([a,b], starts, ⟨2,1,1,[1],⟨s.id,false,[s.firstValue]⟩⟩)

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
  deriving FromJson, ToJson, DecidableEq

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

/-- Observable writer/reader boundary for a batch; calls are advertised together and
    tool results can settle in any permutation of dispatch order. -/
def advertiseId (id : String) : Action := ⟨true, id⟩
def settleId (id : String) : Action := ⟨false, id⟩

private theorem replay_advertisements (ids pending : List String) (tail : List Action) :
    replayable pending (ids.map advertiseId ++ tail) = true ↔
      ids.Nodup ∧ (∀ x ∈ ids, x ∉ pending) ∧ replayable (ids.reverse ++ pending) tail = true := by
  induction ids generalizing pending with
  | nil => simp
  | cons x xs ih =>
    by_cases member : x ∈ pending
    · simp [replayable, advertiseId, member]
    · have step : replayable pending ((x :: xs).map advertiseId ++ tail) =
            replayable (x :: pending) (xs.map advertiseId ++ tail) := by
        simp [replayable, advertiseId, member]
      rw [step, ih]
      simp only [List.nodup_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      constructor
      · rintro ⟨unique, apart, read⟩
        refine ⟨⟨fun hx => apart x hx (by simp), unique⟩, ?_, read⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact member
        · exact fun h => apart y hy (List.mem_cons_of_mem _ h)
      · rintro ⟨⟨fresh, unique⟩, separate, read⟩
        refine ⟨unique, ?_, read⟩
        intro y hy hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact fresh hy
        · exact separate y (List.mem_cons_of_mem _ hy) hp

private theorem replay_settlements (order pending : List String) (same : pending.Perm order) :
    replayable pending (order.map settleId) = true := by
  induction order generalizing pending with
  | nil => simp [same.eq_nil, replayable]
  | cons x rest ih =>
    have member : x ∈ pending := same.mem_iff.mpr (by simp)
    have remaining := List.Perm.erase x same
    simp only [List.erase_cons_head] at remaining
    simp [settleId, replayable, member, ih _ remaining]

/-- Exact compatibility criterion for the original unvalidated writer and the v4
    outstanding-ID reader, for any batch size and any completion order. -/
theorem original_batch_readable_iff_unique (ids order : List String) (same : ids.Perm order) :
    replayable [] (ids.map advertiseId ++ order.map settleId) = true ↔ ids.Nodup := by
  rw [replay_advertisements]
  simp [replay_settlements order ids.reverse ((List.reverse_perm ids).trans same)]

theorem admitted_batch_is_readable (ids order : List String)
    (same : (admit [] ids).dispatch.Perm order) :
    replayable [] ((admit [] ids).history ++ order.map settleId) = true := by
  by_cases unique : ids.Nodup
  · simp [admit, unique] at same ⊢
    exact (original_batch_readable_iff_unique ids order same).mpr unique
  · simp [admit, unique] at same
    simp [admit, unique, same, replayable]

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

/-- Slot projection within a single session. Original chat nodes are anchored
    at the first occurrence of an ID but receive the latest result for it. -/
def slotProjection {κ : Type} [DecidableEq κ] (callKey : Call → κ) (resKey : Result → κ)
    (calls : List Call) (results : List Result) : List (Nat × Nat × Payload) :=
  (calls.eraseDupsBy (fun a b => decide (callKey a = callKey b))).filterMap fun c =>
    (results.findSomeRev? (fun r => if resKey r = callKey c then some r.payload else none)).map
      (fun p => (c.turn, c.step, p))

theorem raw_id_glues_later_result_to_first_anchor (a b : Call) (r s : Result)
    (same : a.id = b.id) (last : s.payload.id = a.id) :
    slotProjection Call.id (fun t => t.payload.id) [a,b] [r,s] = [(a.turn, a.step, s.payload)] := by
  simp [slotProjection, List.eraseDupsBy, List.eraseDupsBy.loop, same, last, List.findSomeRev?]

theorem occurrence_keys_separate_both_rows {κ : Type} [DecidableEq κ]
    (callKey : Call → κ) (resKey : Result → κ) (a b : Call) (r s : Result)
    (different : callKey a ≠ callKey b)
    (first : resKey r = callKey a)
    (last : resKey s = callKey b) :
    slotProjection callKey resKey
      [a,b] [r,s] = [(a.turn,a.step,r.payload), (b.turn,b.step,s.payload)] := by
  simp [slotProjection, List.eraseDupsBy, List.eraseDupsBy.loop, List.findSomeRev?, first, last, Ne.symm different]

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
inductive BatchEvent | declare (id : String) | endStream | endTurn | reload

structure BatchState where
  streamed : List String := []
  attempts : List (List String) := []
  admission : Admission := ⟨[], []⟩
  ended : Bool := false

def batchEvent (s : BatchState) : BatchEvent → BatchState
  | .declare id => { s with streamed := s.streamed ++ [id] }
  | .endStream =>
    let admission := admit s.admission.history s.streamed
    { s with admission, attempts := if s.streamed.Nodup then s.attempts else s.attempts ++ [s.streamed] }
  | .endTurn => { s with ended := !s.attempts.isEmpty }
  | .reload => s

/-- Project the rejection path at the same boundaries as the Web fixture. -/
def rejectedBatchSteps (ids : List String) : List Json :=
  if ids.Nodup then [] else
    let ops := ids.map BatchEvent.declare ++ [.endStream, .endTurn, .reload]
    ((ops.scanl batchEvent {}).tail).map fun s => Json.mkObj [
      ("streamed", toJson s.streamed), ("attempts", toJson s.attempts),
      ("prepares", toJson s.admission.dispatch), ("bodies", toJson s.admission.dispatch),
      ("advertised", toJson (s.admission.history.map Action.id)), ("results", toJson ([] : List String)),
      ("ends", toJson (if s.ended then ["INVALID_RESPONSE"] else []))]

inductive RecoveryAction | barrier | kill | coldRead | adopt | refresh
  deriving FromJson

structure RecoveryScript where
  script : SplitScript
  ops : List RecoveryAction
  deriving FromJson

/-- Passive opening repairs the reader's view. Adoption makes it durable;
    killing a process alone cannot synthesize a durable tool result. -/
def recoverySteps (i : RecoveryScript) : List Json := Id.run do
  let s := i.script
  let (_, starts, _) := scriptedPrefix s
  let mut durable := false
  let mut visible := false
  let mut frames := []
  for op in i.ops do
    match op with
    | .coldRead => visible := true
    | .adopt => durable := visible
    | .kill => visible := durable
    | _ => pure ()
    let codes := fun (repaired : Bool) => [""] ++
      (if repaired then [if s.secondStarted then "TOOL_OUTCOME_UNKNOWN" else "TOOL_NOT_STARTED"] else [])
    frames := frames ++ [Json.mkObj [("durable", toJson (codes durable)), ("view", toJson (codes visible)),
      ("ends", toJson (if visible then ["interrupted"] else [])),
      ("effects", toJson (starts.map Call.arg)), ("requests", toJson ([[], [s.id]] : List (List String)))]]
  return frames

end Unit31
