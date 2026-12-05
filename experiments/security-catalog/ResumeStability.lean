import RecoveryClaim
import SessionRegistry
import «WriterPublicationProgram.types»

namespace HarnessSecurity.ResumeStability
open Lean Fork ColdRestore

/-- The constructor appends one ordinary seed marker unless the repaired file
    already ends with one. Its timestamp is supplied by the caller's clock. -/
def marker (base : List Json) (clock : Json) : List Json :=
  if (base.getLast?.map kind) = some "session/end-seed" then []
  else [row "session/end-seed" base.length clock (obj [])]

def history (events : List Json) (clock : Json) : Option (List Json) := do
  let closers ← repair events
  let base := events ++ closers
  return base ++ marker base clock

theorem prepared_history (sid : String) (s : ColdRestore.Source) (clock : Json) (events : List Json)
    (ready : (cold sid s clock).prepared = some events) :
    history s.persisted clock = some events := by
  unfold cold at ready
  split at ready
  · contradiction
  · split at ready
    · contradiction
    · rename_i closers hr
      dsimp only at ready
      split at ready
      · contradiction
      · simpa [history,hr,marker] using ready

private theorem repaired_turn_closed (events closers : List Json) (done : repair events = some closers) :
    ((events ++ closers).foldl observe {}).turn = none := by
  cases opened : (events.foldl observe {}).turn with
  | none =>
    have empty : closers = [] := by simpa [repair,opened] using done.symm
    simpa [empty] using opened
  | some turn =>
    cases ending : events.getLast? with
    | none =>
      have emp : events = [] := List.getLast?_eq_none_iff.mp ending
      subst events
      contradiction
    | some last =>
      cases inbox : events.foldlM inboxEvent {} with
      | none => simp [repair,opened,ending,inbox] at done
      | some state =>
        simp [repair,opened,ending,inbox,-List.append_assoc] at done
        subst closers
        rw [← List.append_assoc,List.foldl_append]
        rfl

private theorem marked (base : List Json) (clock : Json) :
    ((base ++ marker base clock).getLast?.map kind) = some "session/end-seed" := by
  unfold marker
  split <;> simp_all
  rfl

private theorem marker_preserves_turn (base : List Json) (clock : Json) :
    ((base ++ marker base clock).foldl observe {}).turn = (base.foldl observe {}).turn := by
  unfold marker
  split <;> simp only [List.append_nil,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

/-- A second cold read of the complete prepared file has no repair to append
    and its constructor emits no additional marker, even with a different clock. -/
theorem repeated_resume (events restored : List Json) (first second : Json)
    (done : history events first = some restored) :
    repair restored = some [] ∧ marker restored second = [] ∧ history restored second = some restored := by
  cases hr : repair events with
  | none => simp [history,hr] at done
  | some closers =>
    have shape : restored = (events ++ closers) ++ marker (events ++ closers) first := by
      simpa [history,hr] using done.symm
    subst restored
    have closed := (marker_preserves_turn (events ++ closers) first).trans (repaired_turn_closed _ _ hr)
    have noRepair := balanced_repair_empty _ closed
    have noMark : marker ((events ++ closers) ++ marker (events ++ closers) first) second = [] := by
      rw [marker, marked]; rfl
    exact ⟨noRepair,noMark,by simp [history,noRepair,noMark,-List.append_assoc]⟩

/-- Both guarded write-handle appends are skipped on a complete repeat read.
    The extractor checks the two TS guards lower to the same LemmaScript term. -/
theorem repeated_append_guards (events restored : List Json) (first second : Json)
    (done : history events first = some restored) :
    (repair restored).map (fun rows => Pure.wpNeedsAppend rows.length) = some false ∧
      Pure.wpNeedsAppend (marker restored second).length = false := by
  obtain ⟨noRepair,noMarker,_⟩ := repeated_resume _ _ first second done
  rw [noRepair,noMarker]
  exact ⟨rfl,rfl⟩

/-- Read the claims back at the offset where the original file ended.
    A resume marker following the repair cannot be mistaken for a result. -/
theorem restored_claims (sid : String) (s : ColdRestore.Source) (clock : Json) (restored : List Json)
    (ready : (cold sid s clock).prepared = some restored) (turn : Nat) (last : Json) (key : String)
    (opened : (s.persisted.foldl observe {}).turn = some turn) (ending : s.persisted.getLast? = some last) :
    RecoveryClaim.claims key s.persisted (restored.drop s.persisted.length) =
      (s.persisted.foldl (RecoveryKeys.advance key) none).toList.map (fun c => RecoveryClaim.expected c.id c.started) := by
  have plan := prepared_history _ _ _ _ ready
  cases hr : repair s.persisted with
  | none => simp [history,hr] at plan
  | some closers =>
    have shape : restored = s.persisted ++ (closers ++ marker (s.persisted ++ closers) clock) := by
      simpa [history,hr] using plan.symm
    have lengthEq := congrArg List.length (RecoveryKeys.repair_tool_prefix _ _ _ _ opened ending hr)
    simp only [List.length_take,List.length_map,List.length_zipIdx] at lengthEq
    have enough : (s.persisted.foldl observe {}).calls.length ≤ closers.length := by omega
    rw [shape,List.drop_left]
    have exactClaims := RecoveryClaim.claims_from_file _ _ _ _ key opened ending hr
    simpa only [RecoveryClaim.claims,List.take_append_of_le_length enough] using exactClaims

theorem reopened_agent_history (sid : String) (s next : ColdRestore.Source) (first second : Json) (restored again : List Json)
    (prepared : (cold sid s first).prepared = some restored) (sameFile : next.persisted = restored)
    (reopened : (cold sid next second).prepared = some again) :
    again = restored := by
  have stable := (repeated_resume _ _ first second (prepared_history _ _ _ _ prepared)).2.2
  have replay := prepared_history _ _ _ _ reopened
  rw [sameFile,stable] at replay
  exact (Option.some.inj replay).symm

private theorem delivered_plan (registry : SessionRegistry.Registry) (sid : String) (src : ColdRestore.Source)
    (clock : Json) (object token : Nat) (newRows : List Json) (flushed live invoked : Bool)
    (session : SessionRegistry.Session)
    (delivered : SessionRegistry.resumeArg registry sid src clock object token newRows flushed live invoked = some session) :
    ∃ rows, history src.persisted clock = some rows ∧ session.events = rows ++ newRows := by
  cases h : (cold sid src clock).prepared with
  | none => simp [SessionRegistry.resumeArg,h] at delivered
  | some rows =>
    have seen := (SessionRegistry.resume_delivered_history _ _ _ _ _ _ _ _ _ _ _ delivered).2.2.2
    exact ⟨rows,prepared_history _ _ _ _ h,by rw [seen,(restored_history _ _ _ _ h).2.2]⟩

/-- The session/created observer of the second agent sees the same restored
    rows, followed only by events emitted since that agent was prepared. -/
theorem repeated_publication (r t : SessionRegistry.Registry) (sid : String) (s next : ColdRestore.Source)
    (first second : Json) (a b tokenA tokenB : Nat) (extra : List Json)
    (fa la ia fb lb ib : Bool) (one two : SessionRegistry.Session)
    (firstSeen : SessionRegistry.resumeArg r sid s first a tokenA [] fa la ia = some one)
    (sameFile : next.persisted = one.events)
    (secondSeen : SessionRegistry.resumeArg t sid next second b tokenB extra fb lb ib = some two) :
    two.events = one.events ++ extra := by
  obtain ⟨rows,plan,firstRows⟩ := delivered_plan _ _ _ _ _ _ _ _ _ _ _ firstSeen
  obtain ⟨again,replay,secondRows⟩ := delivered_plan _ _ _ _ _ _ _ _ _ _ _ secondSeen
  simp only [List.append_nil] at firstRows
  rw [sameFile,firstRows,(repeated_resume _ _ first second plan).2.2] at replay
  rw [secondRows,firstRows,Option.some.inj replay]

end HarnessSecurity.ResumeStability
