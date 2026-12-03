import ApprovalLog

namespace HarnessSecurity.ColdRestore
open Lean Fork

structure Claim where
  message : Json
  target : String

structure Inbox where
  nextStep : List Json := []
  nextTurn : List Json := []
  claims : List Claim := []

private def sameId (a b : Json) := txt a "id" == txt b "id"

private def claim (c : Claim) : List Claim → List Claim
  | [] => [c]
  | h::t => if sameId c.message h.message then c::t else h::claim c t

private def unclaim (cs : List Claim) (m : Json) := cs.filter (fun c => !sameId c.message m)

def inboxEvent (s : Inbox) (e : Json) : Option Inbox := do
  let d := data e
  match kind e with
  | "agent/inbox/moved" =>
    let i ← (val d "from").getNat?.toOption
    let m ← s.nextTurn[i]?
    if !sameId m (val d "message") || (val d "to").getNat?.toOption != some s.nextStep.length then none
    else pure {s with nextTurn := s.nextTurn.eraseIdx i, nextStep := s.nextStep ++ [m]}
  | "agent/inbox/spliced" =>
    let target := txt d "target"
    if target ≠ "next-step" ∧ target ≠ "next-turn" then none else
      let q := if target = "next-step" then s.nextStep else s.nextTurn
      let start := nat d "start"
      let count := nat d "removedCount"
      let inserted := arr (val d "inserted")
      let removed := (q.drop start).take count
      let updated := q.take start ++ inserted ++ q.drop (start+count)
      let claimed := if (d.getObjVal? "outcome").isOk || !inserted.isEmpty then s.claims else
        removed.foldl (fun cs m => claim ⟨m,target⟩ cs) s.claims
      let cs := inserted.foldl unclaim claimed
      pure (if target = "next-step" then {s with nextStep := updated,claims := cs}
        else {s with nextTurn := updated,claims := cs})
  | "user/message" => pure {s with claims := unclaim s.claims d}
  | "turn/start" | "step/end" | "turn/end" => pure {s with claims := []}
  | _ => pure s

private def restores (s : Inbox) : List (String × Json) :=
  ["next-step","next-turn"].filterMap fun target =>
    let ms := (s.claims.filter (·.target == target)).map (·.message)
    if ms.isEmpty then none else some ("agent/inbox/spliced",obj [("target",toJson target),("start",toJson 0),("inserted",toJson ms)])

def repair (events : List Json) : Option (List Json) := do
  let s := events.foldl observe {}
  match s.turn,events.getLast? with
  | some turn,some last =>
    let time := val last "time"
    let base := seq last + 1
    let results := s.calls.zipIdx.map fun (c,i) => recoveryResult true c (base+i) time
    let first := base + results.length
    let cancelled := ApprovalLog.cancelRows events first time
    let inbox ← events.foldlM inboxEvent {}
    let steps := s.step.toList.map fun k => ("step/end",obj [("turn",toJson turn),("step",toJson k)])
    let tail := restores inbox ++ steps
    let next := first + cancelled.length
    let lastSeq := next + tail.length
    let finish := row "turn/end" lastSeq time (obj [("turn",toJson turn),("reason",obj [("kind","interrupted")])])
    pure (((results ++ cancelled) ++ tail.zipIdx.map (fun ((tag,d),i) => row tag (next+i) time d)) ++ [finish])
  | _,_ => pure []

theorem balanced_repair_empty (events : List Json) (closed : (events.foldl observe {}).turn = none) :
    repair events = some [] := by simp [repair,closed]

/-- The approval cancellation interval in the actual repair output, between
tool results and inbox/step/turn closers. Positions here index the repair suffix. -/
theorem recovered_approval_interval (events cs : List Json) (turn : Nat) (last : Json)
    (opened : (events.foldl observe {}).turn = some turn) (endOfLog : events.getLast? = some last)
    (done : repair events = some cs) :
    let n := (events.foldl observe {}).calls.length
    (cs.drop n).take (ApprovalLog.pending events).ids.length =
      ApprovalLog.cancelRows events (seq last+1+n) (val last "time") := by
  cases h : events.foldlM inboxEvent {} with
  | none => simp [repair,opened,endOfLog,h] at done
  | some inbox =>
    simp [repair,opened,endOfLog,h,-List.append_assoc] at done
    subst cs
    dsimp only
    simp [List.append_assoc,ApprovalLog.cancelRows]

private theorem completed_ends (events cs : List Json) (done : repair events = some cs) :
    cs = [] ∨ ∃ pre n time payload, cs = pre ++ [row "turn/end" n time payload] := by
  cases o : (events.foldl observe {}).turn with
  | none => left; simpa [repair,o] using done.symm
  | some turn =>
    cases last : events.getLast? with
    | none => left; simpa [repair,o,last] using done.symm
    | some evt =>
      cases h : events.foldlM inboxEvent {} with
      | none => simp [repair,o,last,h] at done
      | some inbox =>
        right
        simp [repair,o,last,h,-List.append_assoc] at done
        exact ⟨_,_,_,_,done.symm⟩

theorem recovery_idempotent (events cs : List Json) (done : repair events = some cs) :
    repair (events ++ cs) = some [] := by
  rcases completed_ends _ _ done with rfl | ⟨pre,n,time,payload,rfl⟩
  · simpa using done
  · apply balanced_repair_empty
    rw [← List.append_assoc,List.foldl_append]
    rfl

structure Header where
  id : String
  hasCwd : Bool
  origin : String

structure Source where
  observed : Header
  projectionReady : Bool
  publishedOrigin : Option String
  diskHeader : Header
  persisted : List Json
  inherited : Nat
  prepareOK : Bool

structure Stage where
  writeHandle : Option String := none
  repairAppend : List Json := []
  suffixAppend : List Json := []
  prepared : Option (List Json) := none
  inherited : Option Nat := none

private def refused (sid : String) (s : Source) :=
  Pure.resumeRefusedHeader s.observed.id sid s.observed.hasCwd ||
      Pure.resumeSubagentOwned s.observed.origin || !s.projectionReady ||
      (s.publishedOrigin.any Pure.resumeSubagentOwned)

/-- A successful write-open and complete read of the selected handle;
prepareOK summarizes the other header, envelope and transition validations.
The sampled clock is used only for the constructor's ordinary resume marker. -/
def cold (sid : String) (s : Source) (clock : Json) : Stage :=
  if refused sid s then {} else
    let opened : Stage := {writeHandle := some sid}
    match repair s.persisted with
    | none => opened
    | some closers =>
      let written := {opened with repairAppend := closers}
      if s.diskHeader.id != sid || !s.prepareOK then written else
        let base := s.persisted ++ closers
        let mark := if (base.getLast?.map kind) = some "session/end-seed" then [] else
          [row "session/end-seed" base.length clock (obj [])]
        {written with prepared := some (base ++ mark),suffixAppend := mark,inherited := some s.inherited}

def resume (sid : String) (read : String → Option Source) (clock : Json) :=
  (read sid).map (fun s => cold sid s clock)

theorem other_sessions_private (sid : String) (s t : String → Option Source) (clock : Json) (agree : s sid = t sid) :
    resume sid s clock = resume sid t clock := by simp [resume,agree]

theorem open_requires_ordinary_target (sid : String) (s : Source) (clock : Json) (actual : String)
    (opened : (cold sid s clock).writeHandle = some actual) :
    actual = sid ∧ s.observed.id = sid ∧ s.observed.hasCwd = true ∧ s.observed.origin ≠ "subagent" ∧
      s.projectionReady = true ∧ s.publishedOrigin ≠ some "subagent" := by
  unfold cold at opened
  split at opened
  · simp at opened
  · rename_i gate
    have who : s.observed.id = sid ∧ s.observed.hasCwd = true ∧ s.observed.origin ≠ "subagent" ∧
        s.projectionReady = true ∧ s.publishedOrigin ≠ some "subagent" := by
      cases hp : s.publishedOrigin <;> simp_all [refused,Pure.resumeRefusedHeader,Pure.resumeSubagentOwned]
    refine ⟨?_,who⟩
    split at opened
    · exact (Option.some.inj opened).symm
    · split at opened <;> exact (Option.some.inj opened).symm

theorem restored_history (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) :
    s.diskHeader.id = sid ∧ (cold sid s clock).inherited = some s.inherited ∧
    events = s.persisted ++ (cold sid s clock).repairAppend ++ (cold sid s clock).suffixAppend := by
  by_cases deny : refused sid s = true
  · simp [cold,deny] at ok
  · cases hr : repair s.persisted with
    | none => simp [cold,deny,hr] at ok
    | some cs =>
      by_cases same : s.diskHeader.id = sid <;> cases hp : s.prepareOK <;>
        simp_all [cold]

end HarnessSecurity.ColdRestore
