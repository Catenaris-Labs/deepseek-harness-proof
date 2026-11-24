import Model
import Lean.Data.Json
open Lean
open Model (LoggedCall LoggedResult LoggedToolPayload)
namespace Unit31

attribute [local simp] Model.occurrence

structure SplitScript where
  id : Model.ToolCallId
  firstTool : String
  secondTool : String
  firstArg : String
  secondArg : String
  firstValue : String
  secondStarted : Bool
  deriving FromJson

/-- Sequence numbers are symbolic positions in the model's private journal.
    The driver compares rendered values, never the Host's allocation against these numbers. -/
def scriptedPrefix (s : SplitScript) : List LoggedCall × List LoggedCall × LoggedResult :=
  let a : LoggedCall := ⟨0, 1, 1, s.id, s.firstTool, s.firstArg⟩
  let b : LoggedCall := ⟨3, 1, 2, s.id, s.secondTool, s.secondArg⟩
  let starts := [{a with seq := 1}] ++ (if s.secondStarted then [{b with seq := 4}] else [])
  ([a,b], starts, ⟨2,1,1,[1],⟨s.id,false,[s.firstValue]⟩⟩)

/-- Use the durable source edge within one session. The model-supplied ID may repeat. -/
def owner (calls : List LoggedCall) (sources : List Nat) : Option LoggedCall :=
  match sources with
  | [seq] => calls.find? (fun c => c.seq == seq)
  | _ => none

theorem two_calls_have_distinct_owners (a b : LoggedCall) (different : a.seq ≠ b.seq) :
    owner [a,b] [a.seq] = some a ∧ owner [a,b] [b.seq] = some b := by
  simp [owner, different]

structure Card extends Model.ToolCardDisplay where
  name : Model.ToolName
  deriving FromJson, ToJson, DecidableEq

def card (c : LoggedCall) (p : LoggedToolPayload) : Card :=
  ⟨⟨c.turn, c.id, if p.failed then "error" else "ok", p.values⟩, c.name⟩

def cardsFor (calls : List LoggedCall) (results : List LoggedResult) : List Card :=
  results.filterMap (fun r => (owner calls r.sources).map (fun c => card c r.payload))

theorem render_both_occurrences (a b : LoggedCall) (r s : LoggedResult) (different : a.seq ≠ b.seq)
    (hr : r.sources = [a.seq]) (hs : s.sources = [b.seq]) :
    cardsFor [a,b] [r,s] = [card a r.payload, card b s.payload] := by
  obtain ⟨ha,hb⟩ := two_calls_have_distinct_owners a b different
  simp [cardsFor, hr, hs, ha, hb]

theorem turn_and_id_cannot_identify_occurrence (a b : LoggedCall)
    (ht : a.turn = b.turn) (hi : a.id = b.id) (different : a.seq ≠ b.seq) :
    ¬ ∃ lookup : Nat × Model.ToolCallId → Nat, lookup (a.turn,a.id) = a.seq ∧ lookup (b.turn,b.id) = b.seq := by
  rintro ⟨_, ha, hb⟩
  rw [ht, hi] at ha
  exact different (ha.symm.trans hb)

export Model (CallLogAction replayable)

theorem duplicate_while_outstanding (id : Model.ToolCallId) (tail : List CallLogAction) :
    replayable [] (⟨true,id⟩ :: ⟨true,id⟩ :: tail) = false := by simp [replayable]

theorem reuse_after_settlement (id : Model.ToolCallId) :
    replayable [] [⟨true,id⟩, ⟨false,id⟩, ⟨true,id⟩, ⟨false,id⟩] = true := by simp [replayable]

/-- Reject an ambiguous assistant batch atomically, before it becomes visible history. -/
structure BatchAdmission where
  dispatch : List Model.ToolCallId
  history : List CallLogAction
  deriving DecidableEq

def admit (history : List CallLogAction) (ids : List Model.ToolCallId) : BatchAdmission :=
  if ids.Nodup then ⟨ids, history ++ ids.map (fun id => ⟨true,id⟩)⟩ else ⟨[],history⟩

theorem duplicate_batch_runs_nothing (history : List CallLogAction) (ids : List Model.ToolCallId) (h : ¬ids.Nodup) :
    (admit history ids).dispatch = [] := by simp [admit, h]

theorem rejected_batch_preserves_readable_history (history : List CallLogAction) (ids : List Model.ToolCallId)
    (bad : ¬ids.Nodup) (valid : replayable [] history = true) :
    (admit history ids).history = history ∧ replayable [] (admit history ids).history = true := by
  simp [admit, bad, valid]

theorem distinct_batch_keeps_dispatch_order (history : List CallLogAction) (ids : List Model.ToolCallId) (h : ids.Nodup) :
    (admit history ids).dispatch = ids := by simp [admit, h]

/-- Observable writer/reader boundary for a batch; calls are advertised together and
    tool results can settle in any permutation of dispatch order. -/
def advertiseId (id : Model.ToolCallId) : CallLogAction := ⟨true, id⟩
def settleId (id : Model.ToolCallId) : CallLogAction := ⟨false, id⟩

private theorem replay_advertisements (ids pending : List Model.ToolCallId) (tail : List CallLogAction) :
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

private theorem replay_settlements (order pending : List Model.ToolCallId) (same : pending.Perm order) :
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
theorem original_batch_readable_iff_unique (ids order : List Model.ToolCallId) (same : ids.Perm order) :
    replayable [] (ids.map advertiseId ++ order.map settleId) = true ↔ ids.Nodup := by
  rw [replay_advertisements]
  simp [replay_settlements order ids.reverse ((List.reverse_perm ids).trans same)]

theorem admitted_batch_is_readable (ids order : List Model.ToolCallId)
    (same : (admit [] ids).dispatch.Perm order) :
    replayable [] ((admit [] ids).history ++ order.map settleId) = true := by
  by_cases unique : ids.Nodup
  · simp [admit, unique] at same ⊢
    exact (original_batch_readable_iff_unique ids order same).mpr unique
  · simp [admit, unique] at same
    simp [admit, unique, same, replayable]

/-- The session batch transition writes exactly the edges consumed by the
    component reader, for every batch size and permutation of completions. -/
theorem session_original_batch_reads_iff (t n : Nat) (calls : List (Model.ToolCallId × Model.CallHead))
    (order : List Model.ToolCallId) (same : (calls.map Prod.fst).Perm order) :
    let written := (Model.executionMachine false false).run [.batch t n calls]
    replayable [] (written.history ++ order.map settleId) = true ↔ (calls.map Prod.fst).Nodup := by
  exact original_batch_readable_iff_unique (calls.map Prod.fst) order same

theorem session_admission_agrees (s : Model.SessionState) (t n : Nat)
    (calls : List (Model.ToolCallId × Model.CallHead)) :
    let ids := calls.map Prod.fst
    let next := Model.sessionStep s (.batch t n calls)
    next.history = (admit s.history ids).history ∧
      next.outstanding = s.outstanding ++ (admit s.history ids).dispatch.map (fun id => ⟨t,n,id⟩) := by
  by_cases unique : (calls.map Prod.fst).Nodup <;>
    simp [Model.sessionStep,Model.admitSessionBatch,admit,unique]

private theorem settle_session_calls (s : Model.SessionState) (order : List Model.CardOccurrence)
    (same : s.outstanding.Perm order) :
    let done := Model.sessionMachine.runFrom s (order.map fun k => .result k false [])
    done.outstanding = [] ∧ done.history = s.history ++ order.map (fun k => settleId k.callId) := by
  induction order generalizing s with
  | nil => exact ⟨same.eq_nil, by simp [Smh.Machine.runFrom]⟩
  | cons k rest ih =>
    have present := same.mem_iff.mpr (List.mem_cons_self (a := k) (l := rest))
    have remaining := same.erase k
    simp only [List.erase_cons_head] at remaining
    obtain ⟨empty,history⟩ := ih (Model.sessionStep s (.result k false [])) remaining
    exact ⟨empty, history.trans (by simp [Model.sessionStep,present,settleId,List.append_assoc])⟩

/-- Drive actual result transitions in completion order and read their persisted edges. -/
theorem session_settled_batch_readable (checked : Bool) (t n : Nat)
    (calls : List (Model.ToolCallId × Model.CallHead)) (order : List Model.ToolCallId)
    (perm : (calls.map Prod.fst).Perm order) :
    let proposed := (Model.executionMachine checked false).run [.batch t n calls]
    let dispatched := if checked && !decide (calls.map Prod.fst).Nodup then [] else order
    let done := Model.sessionMachine.runFrom proposed <| dispatched.map fun id => .result ⟨t,n,id⟩ false []
    replayable [] done.history = true ↔ checked = true ∨ (calls.map Prod.fst).Nodup := by
  let keys := fun id => Model.CardOccurrence.mk t n id
  let start := (Model.executionMachine checked false).run [.batch t n calls]
  by_cases reject : checked && !decide (calls.map Prod.fst).Nodup
  · simp_all [Model.executionMachine,Smh.Machine.run,Smh.Machine.runFrom,Model.admitSessionBatch,replayable]
  · have admitted : ¬(checked = true ∧ ¬(calls.map Prod.fst).Nodup) := by simpa using reject
    have active : start.outstanding.Perm (order.map keys) := by
      simpa [start,Model.executionMachine,Smh.Machine.run,Smh.Machine.runFrom,Model.admitSessionBatch,admitted,keys]
        using perm.map keys
    have ⟨_,history⟩ := settle_session_calls start (order.map keys) active
    simp only [List.map_map, Function.comp_def] at history
    dsimp only
    rw [ite_eq_right reject]
    rw [history]
    have criterion := original_batch_readable_iff_unique (calls.map Prod.fst) order perm
    change replayable [] (start.history ++ order.map settleId) = true ↔ _
    have log : start.history = (calls.map Prod.fst).map advertiseId := by
      simp [start,Model.executionMachine,Smh.Machine.run,Smh.Machine.runFrom,Model.admitSessionBatch,admitted,advertiseId]
    rw [log,criterion]
    cases checked <;> simp_all

def stepKey (turn step : Nat) (id : Model.ToolCallId) := Model.occurrence turn step id

/-- A per-session chat index. A result updates only its own step and call ID. -/
def writeResult (before : Nat × Nat × Model.ToolCallId → Option LoggedToolPayload) (r : LoggedResult) :=
  fun key => if key = stepKey r.turn r.step r.payload.id then some r.payload else before key

def chatCards (calls : List LoggedCall) (results : List LoggedResult) : List Card :=
  let index := results.foldl writeResult (fun _ => none)
  calls.filterMap (fun c => (index (stepKey c.turn c.step c.id)).map (card c))

theorem step_reuse_renders_own_results (a b : LoggedCall) (r s : LoggedResult) (steps : a.step ≠ b.step)
    (hr : (r.turn, r.step, r.payload.id) = (a.turn, a.step, a.id))
    (hs : (s.turn, s.step, s.payload.id) = (b.turn, b.step, b.id)) :
    chatCards [a,b] [r,s] = [card a r.payload, card b s.payload] := by
  simp [chatCards, writeResult, stepKey, hr, hs, steps]

/-- Slot projection within a single session. Original chat nodes are anchored
    at the first occurrence of an ID but receive the latest result for it. -/
def slotProjection {κ : Type} [DecidableEq κ] (callKey : LoggedCall → κ) (resKey : LoggedResult → κ)
    (calls : List LoggedCall) (results : List LoggedResult) : List (Nat × Nat × LoggedToolPayload) :=
  (calls.eraseDupsBy (fun a b => decide (callKey a = callKey b))).filterMap fun c =>
    (results.findSomeRev? (fun r => if resKey r = callKey c then some r.payload else none)).map
      (fun p => (c.turn, c.step, p))

theorem raw_id_glues_later_result_to_first_anchor (a b : LoggedCall) (r s : LoggedResult)
    (same : a.id = b.id) (last : s.payload.id = a.id) :
    slotProjection LoggedCall.id (fun t => t.payload.id) [a,b] [r,s] = [(a.turn, a.step, s.payload)] := by
  simp [slotProjection, List.eraseDupsBy, List.eraseDupsBy.loop, same, last, List.findSomeRev?]

theorem occurrence_keys_separate_both_rows {κ : Type} [DecidableEq κ]
    (callKey : LoggedCall → κ) (resKey : LoggedResult → κ) (a b : LoggedCall) (r s : LoggedResult)
    (different : callKey a ≠ callKey b)
    (first : resKey r = callKey a)
    (last : resKey s = callKey b) :
    slotProjection callKey resKey
      [a,b] [r,s] = [(a.turn,a.step,r.payload), (b.turn,b.step,s.payload)] := by
  simp [slotProjection, List.eraseDupsBy, List.eraseDupsBy.loop, List.findSomeRev?, first, last, Ne.symm different]

structure Rejection where
  attempts : List (List Model.ToolCallId)
  advertised : List Model.ToolCallId
  dispatched : List Model.ToolCallId
  results : List Model.ToolCallId
  terminal : String
  readable : Bool
  deriving FromJson

def judgeRejection (ids : List Model.ToolCallId) (o : Rejection) : Option String := Id.run do
  if ids.Nodup then return some "fixture must contain a repeated ID"
  let plan := admit [] ids
  if o.attempts ≠ [ids] then return some "rejected attempt evidence"
  if o.advertised ≠ plan.history.map Model.CallLogAction.id || o.dispatched ≠ plan.dispatch || !o.results.isEmpty then
    return some "rejected batch reached history or execution"
  if o.terminal ≠ "INVALID_RESPONSE" || !o.readable then return some "rejection not durably readable"
  return none

inductive Surface | runtime | formatRule | readback | live | reload deriving FromJson
structure CallBatchScenario where
  reuse : Bool
  splitSteps : Bool
  surface : Surface
  deriving FromJson

structure CallBatchObservation where
  calls : List LoggedCall
  audit : List LoggedResult
  model : List LoggedToolPayload
  shown : List Card
  actions : List CallLogAction
  readable : Bool
  reloaded : List Card
  deriving FromJson

def judge (s : CallBatchScenario) (o : CallBatchObservation) : Option String := Id.run do
  let [a,b] := o.calls | return some "call count"
  let [r,t] := o.audit | return some "result count"
  let idA := "unit31-first"
  let idB := if s.reuse then idA else "unit31-second"
  let first : LoggedToolPayload := ⟨⟨idA⟩,false,["RESULT_ALPHA"]⟩
  let second : LoggedToolPayload := ⟨⟨idB⟩,true,["RESULT_BETA"]⟩
  if a.id ≠ ⟨idA⟩ || b.id ≠ ⟨idB⟩ || a.name ≠ "unit31_probe" || b.name ≠ a.name
    || a.arg ≠ "ARG_ALPHA" || b.arg ≠ "ARG_BETA" || a.turn ≠ b.turn
    || b.step ≠ (if s.splitSteps then a.step + 1 else a.step) || a.seq ≥ b.seq then
    return some "wrong call identity or placement"
  if owner o.calls r.sources ≠ some a || owner o.calls t.sources ≠ some b
    || r.turn ≠ a.turn || t.turn ≠ b.turn || r.step ≠ a.step || t.step ≠ b.step
    || r.seq ≤ a.seq || t.seq ≤ b.seq || t.seq ≤ r.seq || r.payload ≠ first || t.payload ≠ second then
    return some "durable result attribution"
  if o.model ≠ [first,second] then return some "model result attribution"
  let actions : List CallLogAction := if s.splitSteps then [⟨true,a.id⟩,⟨false,a.id⟩,⟨true,b.id⟩,⟨false,b.id⟩]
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
inductive BatchEvent | declare (id : Model.ToolCallId) | endStream | endTurn | reload

structure BatchState where
  streamed : List Model.ToolCallId := []
  attempts : List (List Model.ToolCallId) := []
  admission : BatchAdmission := ⟨[], []⟩
  ended : Bool := false

def batchEvent (s : BatchState) : BatchEvent → BatchState
  | .declare id => { s with streamed := s.streamed ++ [id] }
  | .endStream =>
    let admission := admit s.admission.history s.streamed
    { s with admission, attempts := if s.streamed.Nodup then s.attempts else s.attempts ++ [s.streamed] }
  | .endTurn => { s with ended := !s.attempts.isEmpty }
  | .reload => s

/-- Project the rejection path at the same boundaries as the Web fixture. -/
def rejectedBatchSteps (ids : List Model.ToolCallId) : List Json :=
  if ids.Nodup then [] else
    let ops := ids.map BatchEvent.declare ++ [.endStream, .endTurn, .reload]
    ((ops.scanl batchEvent {}).tail).map fun s => Json.mkObj [
      ("streamed", toJson s.streamed), ("attempts", toJson s.attempts),
      ("prepares", toJson s.admission.dispatch), ("bodies", toJson s.admission.dispatch),
      ("advertised", toJson (s.admission.history.map Model.CallLogAction.id)), ("results", toJson ([] : List String)),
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
      ("effects", toJson (starts.map LoggedCall.arg)), ("requests", toJson ([[], [s.id]] : List (List Model.ToolCallId)))]]
  return frames

private def occurrenceOf (c : LoggedCall) : Model.CardOccurrence := ⟨c.turn, c.step, c.id⟩

/-- Across distinct steps (including within one turn), the same two tool results drive the shared machines
    and the unit's log-to-row projection. Order is declaration order. -/
theorem shared_split_step_cards (a b : LoggedCall) (r s : LoggedResult)
    (steps : a.step ≠ b.step) (reuse : a.id = b.id)
    (hr : stepKey r.turn r.step r.payload.id = stepKey a.turn a.step a.id)
    (hs : stepKey s.turn s.step s.payload.id = stepKey b.turn b.step b.id) :
    let keys := [occurrenceOf a, occurrenceOf b]
    let events := Model.cardHistory (occurrenceOf a) (occurrenceOf b) r.payload s.payload
    let fields := fun (row : Model.CardOccurrence × LoggedToolPayload) => (row.1.turn, row.1.step, row.2)
    (Model.visibleRows keys Model.CardOccurrence.callId ((Model.cards Model.CardOccurrence.callId LoggedToolPayload).run events)).map fields =
      slotProjection LoggedCall.id (fun v => v.payload.id) [a,b] [r,s] ∧
    (Model.visibleRows keys id ((Model.cards id LoggedToolPayload).run events)).map fields =
      slotProjection (fun c => stepKey c.turn c.step c.id) (fun v => stepKey v.turn v.step v.payload.id) [a,b] [r,s] := by
  dsimp only
  have ne : occurrenceOf a ≠ occurrenceOf b := fun eq => steps (congrArg Model.CardOccurrence.step eq)
  obtain ⟨raw, fixed⟩ := Model.reused_card_rows _ _ r.payload s.payload reuse ne
  have keyNe : stepKey a.turn a.step a.id ≠ stepKey b.turn b.step b.id := by
    intro eq; exact steps (congrArg (fun k => k.2.1) eq)
  have lastId : s.payload.id = a.id := (congrArg (fun k => k.2.2) hs).trans reuse.symm
  rw [raw, fixed, raw_id_glues_later_result_to_first_anchor a b r s reuse lastId,
      occurrence_keys_separate_both_rows _ _ a b r s keyNe hr hs]
  exact ⟨rfl, rfl⟩

/-- The reference reader stores an outstanding set as a duplicate-free list.
    A malformed prefix has no continuation that can repair its first invalid edge. -/
def readEdge (pending : List Model.ToolCallId) (e : CallLogAction) : Option (List Model.ToolCallId) :=
  if e.advertise then
    if e.id ∈ pending then none else some (e.id :: pending)
  else if e.id ∈ pending then some (pending.erase e.id) else none

theorem reader_accepts_prefix_iff (pending : List Model.ToolCallId) (events : List CallLogAction) :
    replayable pending events = ((Model.checkedJournal pending readEdge).run events).any List.isEmpty := by
  induction events generalizing pending with
  | nil => rfl
  | cons e rest ih =>
    cases h : e.advertise <;> by_cases mem : e.id ∈ pending <;>
      simp [replayable,Model.checkedJournal,Smh.Machine.run,Smh.Machine.runFrom,readEdge,h,mem] at *
    all_goals first | exact ih _ | exact (empty_invalid rest).symm
where
  empty_invalid (rest : List CallLogAction) :
      false = (rest.foldl (fun (prev : Option (List Model.ToolCallId)) e => prev.bind (fun s => readEdge s e)) none).any List.isEmpty := by
    induction rest <;> simp_all

/-- A prefix carries its outstanding IDs, even when the prefix itself is not yet
    readable as a complete batch. The invalid prefix is an absorbing state. -/
def pendingAfter (history : List CallLogAction) := history.foldlM readEdge []
def outstandingRefinement : Smh.Refinement (Model.historyFeed (α := CallLogAction) [])
    (Model.checkedJournal [] readEdge) where
  state := pendingAfter
  event := some
  init := rfl
  step xs e := by simp [pendingAfter,Model.historyFeed,Model.checkedJournal,List.foldlM_append]

/-- Read the actual batch writer's persisted call edges after each accepted or
    rejected proposal. The projection ignores rejected proposals atomically. -/
def sessionWriter (turn step : Nat) : Smh.Refinement
    (Model.sessionProtocol {} (fun cs => .batch turn step cs))
    (⟨[],fun history ids => history ++ ids.map advertiseId⟩ :
       Smh.Machine (List CallLogAction) (List Model.ToolCallId)) where
  state s := s.history
  event cs := if (cs.map Prod.fst).Nodup then some (cs.map Prod.fst) else none
  init := rfl
  step s cs := by by_cases h : (cs.map Prod.fst).Nodup <;>
    simp [Model.sessionProtocol,Model.sessionStep,Model.admitSessionBatch,advertiseId,h]

theorem sessionWriterMixed (turn step : Nat) :
    Model.logSlice.Tracks ((sessionWriter turn step).state) :=
  Model.logSlice.tracks _ (fun _ => rfl)

private def sessionWriterDecoder (turn step : Nat) : Model.DecoderFor (sessionWriter turn step) where
  read
    | .batch t n cs => if t = turn ∧ n = step then some cs else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionWriterExecution (turn step : Nat) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.logSlice (sessionWriter turn step) (sessionWriterDecoder turn step)) :=
  Model.protocolExecutionProjection Model.logSlice (sessionWriter turn step) (sessionWriterMixed turn step) (sessionWriterDecoder turn step)

theorem outstandingRefinementInHost :
    Model.HostSubstitution (outstandingRefinement) :=
  Model.substituteInHost _

theorem sessionWriterInHost (turn step : Nat) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionWriterExecution turn step)) :=
  Model.replayInHost _

end Unit31
