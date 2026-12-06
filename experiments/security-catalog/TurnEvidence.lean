import AccountTasks
import ResumeStability
import ResultReadback
import «TurnEvidenceProgram.types»

namespace HarnessSecurity.TurnEvidence
open Lean Fork

inductive Cause | user | parent | disposed | hook (reason : String)
  deriving DecidableEq, Repr

def Cause.tag : Cause → String
  | .user => "user" | .parent => "parent" | .disposed => "disposed" | .hook _ => "hook"

def Cause.message : Cause → String | .hook text => text | _ => ""

/-- Extra enumerable properties on the live reason are not read by this projection. -/
def copied (c : Cause) (_extra : α) : Json :=
  obj ([("kind",toJson c.tag)] ++
    if Pure.turnCauseHasReason c.tag then [("reason",toJson c.message)] else [])

inductive Exit
  | completed | blocked | maxTokens
  | caught (signalAtCatch : Option Cause) (failure : Json)

def ending (x : Exit) (extra : α) : Json :=
  match x with
  | .completed => obj [("kind","completed")]
  | .blocked => obj [("kind","blocked")]
  | .maxTokens => obj [("kind","max-tokens")]
  | .caught none error => obj [("kind","error"),("error",error)]
  | .caught (some c) _ => obj [("kind","aborted"),("reason",copied c extra)]

/-- A throwing append can have already inserted its row in the Session. -/
inductive Append | beforePush | afterPush | returned deriving DecidableEq, Repr

structure Path where
  entryLive : Bool
  start : Append
  restoreReturned : Bool
  deferredEndReturned : Bool
  finish : Append
  deriving Repr

/-- Inputs are sampled separately at the step finally and the turn finally.
    Each callback may change the later sample. A skipped operation succeeds
    vacuously; the wait covers only code that is actually executed. -/
def unwind (live : Bool) (start : Append) (stepFinally stepAborted stepRestore : Bool) (stepPending : Nat)
    (caughtAbort restore : Bool) (pending : Nat) (restoreOK stepOK : Bool) (finish : Append) : Path :=
  ⟨live,start,!Pure.turnRestore caughtAbort restore pending || restoreOK,
    !(stepFinally && Pure.turnDefer stepAborted stepRestore stepPending) || stepOK,finish⟩

def reached (p : Path) := p.entryLive && p.start == .returned && p.restoreReturned && p.deferredEndReturned

def finalRow (turn seq : Nat) (clock reason : Json) :=
  row "turn/end" seq clock (obj [("turn",toJson turn),("reason",reason)])

/-- The writer's next sequence and current turn are read at the final append.
    The trace is the one turn/end written by this invocation, if any. -/
def recorded (p : Path) (turn seq : Nat) (clock : Json) (x : Exit) (extra : α) : List Json :=
  if reached p && p.finish != .beforePush then [finalRow turn seq clock (ending x extra)] else []

def clearedAtEnd (p : Path) := reached p && p.finish == .returned

def continuation (reason : Json) (seq : Nat) (admitted failed : Bool) : Option Nat :=
  if Pure.turnContinue (txt reason "kind") (txt (val reason "error") "code") admitted failed then some seq else none

theorem row_iff (p : Path) (turn seq : Nat) (clock : Json) (x : Exit) (extra : α) (e : Json) :
    e ∈ recorded p turn seq clock x extra ↔
      p.entryLive = true ∧ p.start = .returned ∧ p.restoreReturned = true ∧
      p.deferredEndReturned = true ∧ p.finish ≠ .beforePush ∧ e = finalRow turn seq clock (ending x extra) := by
  unfold recorded
  split <;> simp_all [reached]

theorem copied_reason_private (p : Path) (turn seq : Nat) (clock : Json) (c : Cause)
    (a : α) (b : β) (failure other : Json) :
    recorded p turn seq clock (.caught (some c) failure) a =
      recorded p turn seq clock (.caught (some c) other) b := rfl

theorem abort_clears_retry (seq : Nat) (admitted failed : Bool) (c : Cause) (extra : α) (error : Json) :
    continuation (ending (.caught (some c) error) extra) seq admitted failed = none := by
  have tag : txt (ending (.caught (some c) error) extra) "kind" = "aborted" := rfl
  simp [continuation,tag,Pure.turnContinue]

/-- AccountTasks labels the reason string on the activity controller. For a first
    account cancellation the cancel call supplies the hook kind as well. -/
def accountCatch (a : AccountTasks.Task) (prior : Option Cause) (err : Json) :=
  Exit.caught (prior.orElse fun _ => if AccountTasks.selected "deepseek-account" a
    then some (.hook AccountTasks.hook) else none) err

theorem earlier_cause_first (a : AccountTasks.Task) (prior : Cause) (err : Json) :
    accountCatch a (some prior) err = .caught (some prior) err := rfl

theorem first_signout_evidence (a : AccountTasks.Task) (running : a.phase = .running)
    (bound : AccountTasks.latest a.cached a.unseen = some "deepseek-account") (first : a.reason = none)
    (p : Path) (turn seq : Nat) (clock err : Json) (extra : α) :
    let x := accountCatch a none err
    let reason := obj [("kind","aborted"),("reason",obj [("kind","hook"),("reason",toJson AccountTasks.hook)])]
    (AccountTasks.visit "deepseek-account" a).reason = some AccountTasks.hook ∧
    recorded p turn seq clock x extra =
      (if reached p && p.finish != .beforePush then [finalRow turn seq clock reason] else []) ∧
      ∀ admitted failed, continuation (ending x extra) seq admitted failed = none := by
  intro x reason
  have yes := (AccountTasks.selected_iff _ a).mpr ⟨running,bound⟩
  have eq : x = .caught (some (.hook AccountTasks.hook)) err := by
    simp [x,accountCatch,yes]
  rw [eq]
  exact ⟨by simp [AccountTasks.visit,yes,first],rfl,fun _ _ => abort_clears_retry ..⟩

/-- A subscribed JSONL writer accepted the row. A successful flush covering
    that publication supplies its exact batch position and sync evidence, even
    if the caller saw an exception after the Session committed the end. -/
theorem end_flush_receipt (p : Path) (turn : Nat) (clock : Json) (x : Exit) (extra : α)
    (q : AuditQueue.State Json) (ops : List (Checkpoint.DiskAction Json)) (ls : List Checkpoint.Listener)
    (d h : Checkpoint.Status) (owned : Checkpoint.Listener.jsonl true d h ∈ ls)
    (e : Json) (written : e ∈ recorded p turn (AuditQueue.history q).length clock x extra)
    (flushed : Checkpoint.flush true ((ops.flatMap Checkpoint.lowerDisk).foldl AuditQueue.step
      (AuditQueue.step q (.publish e))) ls = .ok) :
    let rs := Checkpoint.receipts (AuditQueue.step q (.publish e)) ops
    e = finalRow turn (AuditQueue.history q).length clock (ending x extra) ∧
    (rs.flatMap Checkpoint.Receipt.rows)[(AuditQueue.pending q).length]? = some e ∧
    ∃ r ∈ rs, e ∈ r.rows ∧ r.syscall "write" = .ok ∧ r.syscall "file-sync" = .ok ∧
      (r.materialized = false → r.syscall "link" = .ok ∧ r.syscall "session-dir-sync" = .ok) := by
  have src := (row_iff ..).mp written
  exact ⟨src.2.2.2.2.2,NoticeJournal.synced_position q e ops ls d h owned flushed⟩

/-- Link one invocation's committed start to its terminal row in the reopened
    artifact. The intervening rows, writer batching and later publications are
    arbitrary; both positions are fixed by this Session's append order. -/
theorem cancelled_turn_readback (sid : String) (earlier between : List Json) (turn : Nat)
    (startClock endClock : Json) (a : AccountTasks.Task) (running : a.phase = .running)
    (bound : AccountTasks.latest a.cached a.unseen = some "deepseek-account") (first : a.reason = none)
    (p : Path) (atEnd : reached p = true) (pushed : p.finish ≠ .beforePush)
    (failure : Json) (extra : α) :
    let startRow := row "turn/start" earlier.length startClock (obj [("turn",toJson turn)])
    let before := earlier ++ startRow :: between
    let reason := obj [("kind","aborted"),("reason",obj [("kind","hook"),("reason",toJson AccountTasks.hook)])]
    let endRow := finalRow turn before.length endClock reason
    recorded p turn before.length endClock (accountCatch a none failure) extra = [endRow] ∧
      ResultReadback.DurablePair sid before earlier.length startRow endRow := by
  intro startRow before reason endRow
  have exactEnd := (first_signout_evidence a running bound first p turn before.length endClock failure extra).2.1
  refine ⟨by simpa [atEnd,pushed,endRow,reason] using exactEnd,?_⟩
  apply ResultReadback.flushed_pair
  simp [before]

/-- From the published default grant removal and the route listener's actual
    visit to the first-cancelled turn's journal pair. The caught exit presumes
    this turn observed its controller in catch, with the public cause intact. -/
theorem logout_to_reopened_turn (device token parent target sid : String) (host : SecretFile.Host)
    (hd : '\n' ∉ device.toList) (ht : SignInExchange.tokenOK token = true)
    (pub : (SecretFile.replace .erase parent target (GrantLogout.deviceFile device) host).finish = .published)
    (sig : AccountFlight.Signals) (nested : List AccountFlight.Event) (done_ : AccountFlight.Balanced nested)
    (visited : List AccountTasks.Task) (a : AccountTasks.Task) (seen : a ∈ visited)
    (run_ : a.phase = .running) (bound : AccountTasks.latest a.cached a.unseen = some "deepseek-account")
    (fresh : a.reason = none) (beforeStart middle : List Json) (turn : Nat) (t₁ t₂ failure : Json)
    (p : Path) (atEnd : reached p = true) (pushed : p.finish ≠ .beforePush) (extra : α) :
    let file := GrantYamlDocument.document GrantYaml.defaultTag device token
    let notice := AccountFlight.reachesNotice file file parent target true true true true true true host
    let start := row "turn/start" beforeStart.length t₁ (obj [("turn",toJson turn)])
    let prior := beforeStart ++ start :: middle
    let finish := finalRow turn prior.length t₂ (ending (accountCatch a none failure) extra)
    a.id ∈ (AccountTasks.onNotice true notice "deepseek-account" visited).1 ∧
      sig.current ∈ (AccountFlight.afterSignOut sig nested notice).retired ∧
      recorded p turn prior.length t₂ (accountCatch a none failure) extra = [finish] ∧
      ResultReadback.DurablePair sid prior beforeStart.length start finish ∧
      (∀ admitted failed, continuation (ending (accountCatch a none failure) extra) prior.length admitted failed = none) := by
  intro file notice start prior finish
  have delivered := AccountTasks.published_signout device token parent target host hd ht pub sig nested done_ true visited
  have yes := (AccountTasks.selected_iff _ a).mpr ⟨run_,bound⟩
  have why : accountCatch a none failure = .caught (some (.hook AccountTasks.hook)) failure := by simp [accountCatch,yes]
  have pair := cancelled_turn_readback sid beforeStart middle turn t₁ t₂ a run_ bound fresh p atEnd pushed failure extra
  refine ⟨(delivered.2.2.1 a.id).mpr ⟨rfl,a,seen,rfl,run_,bound⟩,delivered.2.1,?_,?_,?_⟩
  · simp [finish,recorded,atEnd,pushed]
  · have same : finish = finalRow turn prior.length t₂
        (obj [("kind","aborted"),("reason",obj [("kind","hook"),("reason",toJson AccountTasks.hook)])]) := by
      dsimp only [finish]; rw [why]; rfl
    rw [same]
    exact pair.2
  · rw [why]; exact fun _ _ => abort_clears_retry ..

/-- If the cold read reaches the committed terminal row, recovery keeps it at
    its original sequence and adds only the constructor's seed marker. -/
theorem cold_keeps_end (rows : List Json) (turn : Nat) (clock endClock reason : Json) :
    let out := rows ++ [finalRow turn rows.length endClock reason]
    ResumeStability.history out clock = some (out ++ [row "session/end-seed" out.length clock (obj [])]) := by
  intro out
  have last : out.getLast? = some (finalRow turn rows.length endClock reason) := by simp [out]
  have shut : (out.foldl observe {}).turn = none := by rw [show out = _ from rfl,List.foldl_append]; rfl
  have tag : kind (finalRow turn rows.length endClock reason) = "turn/end" := rfl
  simp [ResumeStability.history,ColdRestore.repair,shut,ResumeStability.marker,last,tag]

/-- A readable open-turn prefix receives the recovery label "interrupted".
    Its disk evidence does not supply a live cancellation reason. -/
theorem open_cut_evidence (rows closers : List Json) (turn : Nat) (last : Json)
    (opened : (rows.foldl observe {}).turn = some turn) (tailRow : rows.getLast? = some last)
    (repaired : ColdRestore.repair rows = some closers) :
    ∃ earlier n, closers = earlier ++ [finalRow turn n (val last "time") (obj [("kind","interrupted")])] := by
  cases inbox : rows.foldlM ColdRestore.inboxEvent {} with
  | none => simp [ColdRestore.repair,opened,tailRow,inbox] at repaired
  | some state =>
    simp [ColdRestore.repair,opened,tailRow,inbox,-List.append_assoc] at repaired
    exact ⟨_,_,repaired.symm⟩

end HarnessSecurity.TurnEvidence
