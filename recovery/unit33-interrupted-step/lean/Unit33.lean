import Model
import Unit31
open Lean Unit31
open Model (LoggedCall LoggedResult)
namespace Unit33

attribute [local simp] Model.missingToolResult

def unknown (next : Nat) (c : LoggedCall) : LoggedResult :=
  let (reason,sources) := Model.missingToolResult (some c.seq)
  ⟨next, c.turn, c.step, sources, ⟨c.id, true, [reason]⟩⟩


/-- Repair only durable starts. A call's log sequence identifies its occurrence within a session. -/
def plan (known : List LoggedResult) (next : Nat) : List LoggedCall → List (Model.RepairAction LoggedCall LoggedResult)
  | [] => []
  | c :: cs =>
    if known.any (fun r => r.sources == [c.seq]) then plan known next cs
    else .appendResult (unknown next c) :: plan known (next + 1) cs

theorem no_automatic_dispatch (rs : List LoggedResult) (next : Nat) (cs : List LoggedCall) (c : LoggedCall) :
    .dispatch c ∉ plan rs next cs := by
  induction cs generalizing next with
  | nil => simp [plan]
  | cons a rest ih => simp only [plan]; split <;> simp [ih]

theorem pending_second_only (a b : LoggedCall) (r : LoggedResult) (next : Nat)
    (distinct : a.seq ≠ b.seq) (source : r.sources = [a.seq]) :
    plan [r] next [a,b] = [.appendResult (unknown next b)] := by
  simp [plan, source, distinct]

theorem recovered_pair_is_closed (a b : LoggedCall) (r : LoggedResult) (next later : Nat)
    (source : r.sources = [a.seq]) :
    plan [r, unknown next b] later [a,b] = [] := by
  simp [plan, source, unknown]

theorem recovery_preserves_both_cards (a b : LoggedCall) (r : LoggedResult) (next : Nat)
    (steps : a.step ≠ b.step)
    (key : (r.turn,r.step,r.payload.id) = (a.turn,a.step,a.id)) :
    chatCards [a,b] [r, unknown next b] =
      [card a r.payload, ⟨⟨b.turn, b.id, "error", ["unknown"]⟩, b.name⟩] := by
  exact step_reuse_renders_own_results a b r (unknown next b) steps key rfl

/-- Independently of completion order and of any reused model call ID, each
    planned repair points to a durable start for which no result was known. -/
theorem every_planned_unknown_has_unsettled_source (known : List LoggedResult) (starts : List LoggedCall)
    (next : Nat) (r : LoggedResult) (emitted : .appendResult r ∈ plan known next starts) :
    ∃ c ∈ starts, r.sources = [c.seq] ∧ r.payload.id = c.id ∧
      (∀ old ∈ known, old.sources ≠ [c.seq]) := by
  induction starts generalizing next with
  | nil => simp [plan] at emitted
  | cons c rest ih =>
    simp only [plan] at emitted
    split at emitted
    · obtain ⟨d, hd, props⟩ := ih _ emitted
      exact ⟨d, List.mem_cons_of_mem _ hd, props⟩
    · rename_i unsettled
      rcases List.mem_cons.mp emitted with head | tail
      · cases head
        exact ⟨c, by simp, rfl, rfl, by simpa using unsettled⟩
      · obtain ⟨d, hd, props⟩ := ih _ tail
        exact ⟨d, List.mem_cons_of_mem _ hd, props⟩

def scriptedCards (s : SplitScript) : List (Card × List String) :=
  let (_, starts, settled) := scriptedPrefix s
  let results := settled :: (plan [settled] 5 starts).filterMap
    (fun | .appendResult r => some r | _ => none)
  results.filterMap fun r => (owner starts r.sources).map fun c => (card c r.payload, [c.arg])

structure InterruptedStepTrace extends Model.ToolCrashObservation where
  cold : List LoggedResult
  cards : List Card
  refreshed : List Card
  deriving FromJson

def judge (id : Model.ToolCallId) (o : InterruptedStepTrace) : Option String := Id.run do
  let [a,b] := o.calls | return some "expected two starts"
  let [r] := o.before | return some "expected one persisted result"
  if a.id != id || b.id != id || a.turn != b.turn || a.step >= b.step ||
      a.name != b.name || a.name != "unit32_probe" || a.arg != "ARG_ALPHA" || b.arg != "ARG_FRESH" ||
      !(a.seq < r.seq && r.seq < b.seq && b.seq <= o.lastSeq) then return some "wrong crash boundary"
  if r.sources != [a.seq] || r.turn != a.turn || r.step != a.step ||
      r.payload != ⟨id,false,["RESULT_ALPHA"]⟩ then return some "wrong first result"
  let actions := plan o.before (o.lastSeq + 1) o.calls
  let expected := o.before ++ actions.filterMap (fun | .appendResult x => some x | _ => none)
  if o.cold != expected then return some "wrong repaired history"
  if o.terminal != ["interrupted"] then return some "wrong terminal"
  let views := chatCards o.calls expected
  if o.cards != views || o.refreshed != views then return some "wrong restored cards"
  if !o.newEffects.isEmpty then return some "tool replayed"
  return none
/-- A cold cut preserves a known result. Each restart of an unfinished durable
    start publishes the same unknown with the original start's source sequence. -/
def coldResultRefinement (c : LoggedCall) (next : Nat) : Smh.Refinement
    (⟨none,fun saved cold => match cold with
      | none => some (saved.getD (unknown next c))
      | some r => saved.or (some r)⟩ : Smh.Machine (Option LoggedResult) (Option LoggedResult))
    (Model.firstDecision (α := LoggedResult) none) where
  state := id
  event e := some (e.getD (unknown next c))
  init := rfl
  step s e := by cases s <;> cases e <;> rfl

def sessionTrace (k : Model.CardOccurrence) (c : LoggedCall) (next : Nat) : Smh.Refinement Model.observedSession
    (Model.firstDecision (α := LoggedResult) none) :=
  Model.observeUnit (coldResultRefinement c next) fun
    | .restart => some none
    | .signal j (.durableResult r) =>
      if j = k ∧ r.turn = c.turn ∧ r.step = c.step ∧ r.payload.id = c.id then some (some r) else none
    | _ => none

def sessionRecoveredResult (initial : Model.SessionState) (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol initial (fun _ : Unit => .restart))
    (⟨(initial.runs k).map (fun r => (r.started.isSome,r.result)),fun st (_ : Unit) => st.map (fun (p : Bool × Option Model.CardEnd) =>
      (p.1,p.2.or (some (if p.1 then .unknown else .notStarted))))⟩ : Smh.Machine (Option (Bool × Option Model.CardEnd)) Unit) where
  state s := (s.runs k).map (fun r => (r.started.isSome,r.result))
  event := some
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.RunSlot.close,Option.map_map,Function.comp_def]

theorem sessionRecoveredResultMixed (initial : Model.SessionState) (k : Model.CardOccurrence) :
    Model.directorySlice.Tracks ((sessionRecoveredResult initial k).state) :=
  Model.directorySlice.tracks _ (fun _ => rfl)

private def sessionRecoveredResultDecoder (initial : Model.SessionState) (k : Model.CardOccurrence) : Model.DecoderFor (sessionRecoveredResult initial k) where
  read
    | .restart => some ()
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionRecoveredResultExecution (initial : Model.SessionState) (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.directorySlice (sessionRecoveredResult initial k) (sessionRecoveredResultDecoder initial k)) :=
  Model.protocolExecutionProjection Model.directorySlice (sessionRecoveredResult initial k) (sessionRecoveredResultMixed initial k) (sessionRecoveredResultDecoder initial k)

theorem coldResultRefinementInHost (c : LoggedCall) (next : Nat) :
    Model.HostSubstitution (coldResultRefinement c next) :=
  Model.substituteInHost _

theorem sessionRecoveredResultInHost (initial : Model.SessionState) (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionRecoveredResultExecution initial k)) :=
  Model.replayInHost _

end Unit33
