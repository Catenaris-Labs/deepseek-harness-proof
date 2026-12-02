import Unit34.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean Unit31

open Model (LoggedCall LoggedResult)

namespace Unit34

theorem declared_only_after_settlement (a b start : LoggedCall) (r : LoggedResult) (next : Nat)
    (distinct : key a ≠ key b) (started : key start = key a) (settled : resultKey r = key a) :
    repair [start] [r] next [a,b] = [.appendResult (missing next b none)] := by
  simp [repair, started, settled, distinct]

theorem repair_is_closed (a b start : LoggedCall) (r : LoggedResult) (next later : Nat)
    (settled : resultKey r = key a) :
    repair [start] [r, missing next b none] later [a,b] = [] := by
  have closed : resultKey (missing next b none) = key b := rfl
  simp [repair, settled, closed]

theorem recovery_never_dispatches (starts : List LoggedCall) (rs : List LoggedResult) (ds : List LoggedCall)
    (next : Nat) (c : LoggedCall) : .dispatch c ∉ repair starts rs next ds := by
  induction ds generalizing next with
  | nil => simp [repair]
  | cons d rest ih => simp only [repair]; split <;> simp [ih]

theorem head_for_started (start d : LoggedCall) (h : key start = key d) :
    headFor [start] d = start := by simp [headFor, h]

theorem head_for_unstarted (start d : LoggedCall) (h : key start ≠ key d) :
    headFor [start] d = d := by simp [headFor, h]

theorem cards_after_recovery (a b start : LoggedCall) (r : LoggedResult) (next : Nat)
    (distinct : key a ≠ key b) (started : key start = key a) (settled : resultKey r = key a) :
    webCards [a,b] [start] [r, missing next b none] =
      [⟨card start r.payload, [start.arg]⟩, ⟨⟨⟨b.turn, b.id, "error", ["notStarted"]⟩, b.name⟩,[b.arg]⟩] := by
  have other : key start ≠ key b := started ▸ distinct
  have hr : stepKey r.turn r.step r.payload.id = key a := settled
  have hb : stepKey (missing next b none).turn (missing next b none).step
      (missing next b none).payload.id = key b := rfl
  simp [webCards, List.filterMap, writeResult, hr, hb, distinct, head_for_started _ _ started,
    head_for_unstarted _ _ other]
  rfl

theorem missing_start_separates_head_policies (starts : List LoggedCall) (d : LoggedCall)
    (absent : ∀ c ∈ starts, key c ≠ key d) :
    coldHead false starts d = none ∧ coldHead true starts d = some d := by
  have missing : starts.find? (fun c => key c == key d) = none := by
    simpa [List.find?_eq_none] using absent
  simp [coldHead, missing]

theorem repaired_head_matches_projection (starts : List LoggedCall) (d : LoggedCall) :
    coldHead true starts d = some (headFor starts d) := by
  simp only [coldHead, headFor, ite_true]
  cases starts.find? (fun c => key c == key d) <;> rfl

theorem scripted_second_status_follows_start (s : SplitScript) :
    ((scriptedCards s)[1]?).map (fun c => (c.1.values, c.2)) =
      some ([if s.secondStarted then "unknown" else "notStarted"], [s.secondArg]) := by
  cases h : s.secondStarted <;> simp [scriptedCards, coldResults, scriptedPrefix, repair, webCards, key, resultKey,
    missing, headFor, writeResult, stepKey, Model.occurrence, card, h]

theorem fork_before_start_ignores_parent_completion (d start : LoggedCall) (r : LoggedResult)
    (cut : Nat) (declared : d.seq ≤ cut) (laterStart : cut < start.seq) (laterResult : cut < r.seq) :
    let c := forkCut ⟨[d], [start], [r], cut⟩
    repair c.starts c.settled c.next c.declarations = [.appendResult (missing (cut + 2) d none)] ∧
      coldHead true c.starts d = some d := by
  simp [forkCut, declared, Nat.not_le_of_lt laterStart, Nat.not_le_of_lt laterResult, repair, coldHead]

/-- Compare both card policies on the same inherited history. Unrelated starts
    before the cut and a matching start after it are both allowed. -/
theorem fork_declaration_without_start_separates_heads (i : ForkInput) (d : LoggedCall)
    (declared : d ∈ i.declarations) (included : d.seq ≤ i.boundary)
    (unstarted : ∀ c ∈ i.starts, key c = key d → i.boundary < c.seq) :
    let c := forkCut i
    d ∈ c.declarations ∧ coldHead false c.starts d = none ∧ coldHead true c.starts d = some d := by
  refine ⟨List.mem_filter.mpr ⟨declared, by simpa using included⟩,
    missing_start_separates_head_policies _ _ ?_⟩
  intro start inherited same
  obtain ⟨member, before⟩ := List.mem_filter.mp inherited
  exact (Nat.not_le_of_lt (unstarted start member same)) (by simpa using before)

/-- Missing-start and unknown outcomes preserve distinct source edges. -/
def sharedRefinement (next : Nat) (d : LoggedCall) : Smh.FnRefinement
    (Model.missingToolResult) (fun start => ((missing next d start).payload.values, (missing next d start).sources)) where
  input := fun start => start.map LoggedCall.seq
  output := fun p => ([p.1],p.2)
  agrees := by
    intro x
    cases x <;> rfl

/-- For the same journal cut compare the unit repair record and its header with
    the joint restart, including the case in which only a declaration survives. -/
theorem session_closer_matches_repair (s : Model.SessionState) (d : LoggedCall)
    (starts : List LoggedCall) (next : Nat) (phase : Model.ChildPhase) (root : Model.ToolCallId)
    (slot : s.runs ⟨d.turn,d.step,d.id⟩ = some {
      declared := ⟨d.name,d.arg⟩, started := (starts.find? (fun c => key c == key d)).map
        (fun c => ⟨c.name,c.arg⟩), phase := phase, root := root }) :
    let closed := (Model.sessionStep s .restart).runs ⟨d.turn,d.step,d.id⟩
    let decision := missing next d (starts.find? (fun c => key c == key d))
    (closed.map Model.RunSlot.head = some ⟨(headFor starts d).name,(headFor starts d).arg⟩) ∧
    (closed.bind Model.RunSlot.result = some
      (if decision.sources.isEmpty then Model.CardEnd.notStarted else .unknown)) := by
  cases h : starts.find? (fun c => key c == key d) <;>
    simp [Model.sessionStep, slot, h, headFor, missing, Model.RunSlot.head, Model.RunSlot.close]

def headerRefinement (s : Model.SessionState) (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol s cardCutInput) (headerMachine ((s.runs k).map headerEvidence)) where
  state journal := (journal.runs k).map headerEvidence
  event | .start address h => if k = address then some (some h) else none | .restart => some none
  init := rfl
  step j e := by
    cases e with
    | restart =>
      cases slot : j.runs k with
      | none => simp [Model.sessionProtocol,cardCutInput,Model.sessionStep,headerMachine,slot]
      | some r => cases phase : r.phase <;> simp [Model.sessionProtocol,cardCutInput,Model.sessionStep,
          headerMachine,Model.RunSlot.close,headerEvidence,slot,phase]
    | start key h =>
      by_cases same : k = key
      · subst key
        cases slot : j.runs k with
        | none => simp [Model.sessionProtocol,cardCutInput,Model.sessionStep,Model.updateRun,Model.putAt,slot,headerMachine]
        | some r => cases phase : r.phase <;> cases result : r.result <;> simp [Model.sessionProtocol,cardCutInput,
            Model.sessionStep,Model.updateRun,Model.putAt,slot,headerMachine,headerEvidence,phase,result]
      · simp [Model.sessionProtocol,cardCutInput,Model.sessionStep,Model.updateRun,Model.putAt,same]

theorem headerRefinementMixed (s : Model.SessionState) (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((headerRefinement s k).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def headerRefinementDecoder (s : Model.SessionState) (k : Model.CardOccurrence) : Model.DecoderFor (headerRefinement s k) where
  read
    | .restart => some .restart
    | .start j hdr => some (.start j hdr)
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all [cardCutInput] <;> grind
  covers := by intro x; cases x <;> simp [cardCutInput]

def headerRefinementExecution (s : Model.SessionState) (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (headerRefinement s k) (headerRefinementDecoder s k)) :=
  Model.protocolExecutionProjection Model.directorySlice (headerRefinement s k) (headerRefinementMixed s k) (headerRefinementDecoder s k)

theorem headerRefinementInHost (s : Model.SessionState) (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (headerRefinementExecution s k)) :=
  Model.replayInHost _

end Unit34
