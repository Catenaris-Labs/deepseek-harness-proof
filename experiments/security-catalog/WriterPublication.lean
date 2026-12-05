import SdkJournal
import WriterPublicationLayout
import «WriterPublicationProgram.types»

namespace HarnessSecurity.WriterPublication
open JournalRoute

/-- Completed forward milestones up to a wait, refusal, or publication.
    The JSONL backend is mounted; a duplicate live or reserved id is
    refused before the new writer can be installed. Rollback is separate. -/
def completed (mode : Mode) (old : Slot) (count : Nat) : List Stage :=
  if old = .free then (plan mode).take count else []

def claim : Mode → Op
  | .resume => .claim
  | _ => .create

def changes (mode : Mode) (sid : String) (h : Nat) (steps : List Stage) :
    List (JournalRoute.Event Lean.Json) :=
  steps.filterMap fun stage => match stage with
    | .reserve => some (.registry sid (claim mode))
    | .install => some (.registry sid (.adopt "write" h))
    | _ => none

private def writesOnly (steps : List Stage) := steps.filter (fun s => s == .reserve || s == .install)

private theorem layout (mode : Mode) :
    plan mode = [.reserve,.install,.handoff,.suffix,.sessionEnter,.sessionAnnounce,.agentEnter,.agentAnnounce,.ready] := by
  cases mode <;> rfl

private theorem first_two (mode : Mode) (old : Slot) (count : Nat)
    (appeared : Stage.sessionEnter ∈ completed mode old count ∨ Stage.agentEnter ∈ completed mode old count ∨
      Stage.ready ∈ completed mode old count) :
    old = .free ∧ writesOnly (completed mode old count) = [.reserve,.install] ∧ 5 ≤ count := by
  by_cases free : old = .free
  · subst old
    simp only [completed,layout] at *
    rcases Nat.lt_or_ge count 9 with small|large
    · have choices : count=0 ∨ count=1 ∨ count=2 ∨ count=3 ∨ count=4 ∨ count=5 ∨ count=6 ∨ count=7 ∨ count=8 := by omega
      rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all +decide
    · rw [List.take_of_length_le (by simpa using large)]
      exact ⟨trivial,by decide,by omega⟩
  · simp [completed,free] at appeared

private theorem ignore_other (mode : Mode) (sid : String) (h : Nat) (steps : List Stage) :
    changes mode sid h (writesOnly steps) = changes mode sid h steps := by
  induction steps with
  | nil => rfl
  | cons s xs ih => cases s <;> simpa [writesOnly,changes] using ih

/-- At session entry (already before agent announcement/return) the actual
    write-acquisition prefix establishes the premise used by SDK approval
    readback. Interleaved changes after acquisition may concern this session
    provided they do not replace its writer. -/
theorem publication_writer (mode : Mode) (t : Table) (sid : String) (h count : Nat)
    (during : List (JournalRoute.Event Lean.Json)) (same : unaffected sid during)
    (visible : Stage.sessionEnter ∈ completed mode (t sid) count ∨
      Stage.agentEnter ∈ completed mode (t sid) count ∨ Stage.ready ∈ completed mode (t sid) count) :
    let history := changes mode sid h (completed mode (t sid) count) ++ during
    (history.reverse.findSome? (rebind sid)).getD (writer (t sid)) = some h := by
  intro history
  rw [← last_route,flush_selects_event_writer]
  obtain ⟨_,writes,_⟩ := first_two mode (t sid) count visible
  have trace := (ignore_other mode sid h (completed mode (t sid) count)).symm
  rw [writes] at trace
  unfold history tableAfter
  rw [List.foldl_append,trace]
  apply (preserved _ sid during same).trans
  simp [changes,advance,update,changeSlot,writer,Pure.jrAdopt]

theorem pending_claim_not_published (mode : Mode) (sid : String) (t : Table) (h count : Nat)
    (pendingClaim : (tableAfter t (changes mode sid h (completed mode (t sid) count))) sid = .claimed) :
    Stage.sessionEnter ∉ completed mode (t sid) count ∧ Stage.agentEnter ∉ completed mode (t sid) count ∧
      Stage.ready ∉ completed mode (t sid) count := by
  have missing : writer ((tableAfter t (changes mode sid h (completed mode (t sid) count))) sid) = none := by rw [pendingClaim]; rfl
  by_contra! appeared
  have picked := publication_writer mode t sid h count [] (by simp [unaffected]) (by tauto)
  simp only [List.append_nil] at picked
  rw [← last_route,flush_selects_event_writer,missing] at picked
  contradiction

/-- Suffix ready for append, captured from the unpublished session's log at
    the current cursor. A failed or pending append cannot advance that cursor. -/
def suffix (cursor : Nat) (log : List α) (appendOK : Bool) : Option (List α × Nat) :=
  let rows := log.drop cursor
  if Pure.wpNeedsAppend rows.length && !appendOK then none else some (rows,cursor+rows.length)

theorem suffix_coverage (durable extra : List α) (ok : Bool) :
    suffix durable.length (durable ++ extra) ok =
      if extra = [] ∨ ok = true then some (extra,(durable ++ extra).length) else none := by
  classical
  cases extra <;> cases ok <;> simp [suffix,Pure.wpNeedsAppend]

/-- Apply the publication's writer updates to the preceding backend state. -/
def fromPublication (b : SdkJournal.Routing) (mode : Mode) (h count : Nat)
    (later : List (JournalRoute.Event Lean.Json)) : SdkJournal.Routing :=
  let t := SdkJournal.table b
  {b with backend := t, prior := changes mode b.session.id h (completed mode (t b.session.id) count) ++ later}

open SdkJournal DshLiveApproval in
theorem sdk_readback_after_publication
    (cfg : DshSdkEvents.Config) (events : List DshSdkEvents.Event) (aborted settled lim : Bool)
    (key : String) (clients : Clients) (xs : List Change) (registry : ExecutorEntry.Registry)
    (path : List Nat) (i : Nat) (parse : String → Option α) (empty : α) (text : String → α)
    (agent tools : Option Nat) (signal : Nat) (q : Approval.Question) (st : Approval.Stages)
    (p : ExecutorEntry.Instance) (x : BatchAdmission.PreparedInput α)
    (b : Routing) (w : AuditWindow) (mode : Mode) (h count : Nat) (later : List (JournalRoute.Event Lean.Json))
    (same : unaffected b.session.id later)
    (published : Stage.ready ∈ completed mode (table b b.session.id) count) :
    let active := fromPublication b mode h count later
    (p,x) ∈ checkpointEntries (window active w) q st (sdkEntries cfg events aborted settled lim key clients xs registry
      path i (BatchAdmission.inputOf parse empty text agent tools signal) q st) →
    let middle := ApprovalCheckpoint.published w.between
    let first := (b.states h).ack.length + (AuditQueue.pending (b.states h)).length
    ReopensAt b.session.id (b.states h).ack
      ((Checkpoint.receipts (b.states h) (writerScript w x q st)).map Checkpoint.Receipt.rows)
      first (ApprovalLog.askedRow (ApprovalLog.nativeAsk w.auditId (invocation w x)) w.log.length w.askedTime)
      (first + 1 + middle.length) (ApprovalLog.decidedRow w.auditId "allowed-once" (w.log.length+1+middle.length) w.decidedTime) := by
  intro active entered
  have bound := publication_writer mode (table b) b.session.id h count later same (Or.inr (Or.inr published))
  have facts := sdk_approval_receipts cfg events aborted settled lim key clients xs registry path i parse empty text
    agent tools signal q st p x active w h bound entered
  exact facts.2.2.2.1

end HarnessSecurity.WriterPublication
