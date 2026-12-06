import AccountFlight
import «AccountTasksProgram.types»

namespace HarnessSecurity.AccountTasks

inductive Phase | idle | maintenance | running deriving DecidableEq, Repr, Inhabited
def Phase.tag : Phase → String
  | .idle => "idle" | .maintenance => "maintenance" | .running => "running"

/-- A committed request/context contributes its provider. Every other event
    leaves the fold alone, even if the event data mentions a provider. -/
def latest (cached : Option String) (tail : List (Option String)) : Option String :=
  tail.foldl (fun prev route => route.orElse (fun _ => prev)) cached

theorem resumed_fold (start : Option String) (first second : List (Option String)) :
    latest (latest start first) second = latest start (first ++ second) := (List.foldl_append ..).symm

private theorem no_update (cached : Option String) (events : List (Option String))
    (quiet : ∀ e ∈ events, e = none) : latest cached events = cached := by
  induction events generalizing cached with
  | nil => rfl
  | cons e es ih =>
    rw [show e = none from quiet e (by simp)]
    exact ih cached (fun x hx => quiet x (by simp [hx]))

theorem last_binding (cached : Option String) (earlier later : List (Option String)) (provider : String)
    (quiet : ∀ e ∈ later, e = none) :
    latest cached (earlier ++ some provider :: later) = some provider := by
  rw [← resumed_fold]
  exact no_update _ later quiet

/-- The writer compares provider, model, context window and system prompt update.
    The final flag is the disjunction of the three non-provider comparisons. -/
def bindingEvent (old : Option String) (provider : String) (otherFieldsDiffer : Bool) :=
  if Pure.taskContextWrite old.isSome (old.getD "") provider otherFieldsDiffer then [some provider] else []

theorem bound_provider (cached : Option String) (events : List (Option String)) (provider : String)
    (otherFieldsDiffer : Bool) :
    latest cached (events ++ bindingEvent (latest cached events) provider otherFieldsDiffer) = some provider := by
  rw [← resumed_fold]
  cases h : latest cached events with
  | none => simp [bindingEvent,Pure.taskContextWrite,latest]
  | some old =>
    by_cases eq : old = provider <;> cases otherFieldsDiffer <;> simp_all [bindingEvent,Pure.taskContextWrite,latest]

structure Task where
  id : Nat
  phase : Phase
  cached : Option String
  unseen : List (Option String)
  /-- The first reason on the native activity signal, or none before abort. -/
  reason : Option String
  inbox : List Nat
  unadmitted : List Nat
  wake : Bool
  restore : Bool
  deriving DecidableEq, Repr, Inhabited

def selected (p : String) (a : Task) : Bool :=
  let route := latest a.cached a.unseen
  Pure.taskLogoutSelect (Pure.taskPublicStatus a.phase.tag) route.isSome (route.getD "") p

theorem selected_iff (p : String) (a : Task) :
    selected p a = true ↔ a.phase = .running ∧ latest a.cached a.unseen = some p := by
  unfold selected
  cases phase : a.phase <;> cases route : latest a.cached a.unseen <;>
    simp [Phase.tag,Pure.taskPublicStatus,Pure.taskLogoutSelect]

def hook := "deepseek-account/signed-out"

/-- Direct writes of ReactLoopAgent.cancel({kind: 'hook', …}, {keepInbox: true}).
    A synchronous abort observer may subsequently perform its own writes. -/
def visit (p : String) (a : Task) : Task :=
  if selected p a then {a with reason := a.reason.orElse (fun _ => some hook)} else a

def report (p : String) (agents : List Task) := agents.any (selected p)
def calls (p : String) (agents : List Task) := (agents.filter (selected p)).map Task.id

theorem called_iff (p : String) (agents : List Task) (id : Nat) :
    id ∈ calls p agents ↔ ∃ a ∈ agents, a.id = id ∧ a.phase = .running ∧ latest a.cached a.unseen = some p := by
  simp only [calls,List.mem_map,List.mem_filter,selected_iff]
  constructor
  · rintro ⟨a,⟨mem,eligible⟩,eq⟩
    exact ⟨a,mem,eq,eligible⟩
  · rintro ⟨a,mem,eq,eligible⟩
    exact ⟨a,⟨mem,eligible⟩,eq⟩

/-- At equal observations, the registered confirmation report is true exactly
    when the cancellation pass issues at least one call. -/
theorem report_matches_calls (p : String) (agents : List Task) :
    report p agents = true ↔ calls p agents ≠ [] := by
  induction agents with
  | nil => simp [report,calls]
  | cons a rest ih =>
    cases h : selected p a <;> simp_all [report,calls]

theorem direct_effect (p : String) (a : Task) :
    let b := visit p a
    b.inbox = a.inbox ∧ b.unadmitted = a.unadmitted ∧ b.wake = a.wake ∧
      b.restore = a.restore ∧
      (selected p a = false → b = a) ∧
      (selected p a = true → b.reason = some (a.reason.getD hook)) := by
  cases h : selected p a <;> cases r : a.reason <;> simp [visit,h,r]

/-- Selection and inbox observations survive repeated direct cancellations. -/
theorem repeat_visit (p : String) (a : Task) : visit p (visit p a) = visit p a := by
  cases h : selected p a with
  | false => simp [visit,h]
  | true =>
    have same (r : Option String) : selected p {a with reason := r} = true := h
    cases r : a.reason <;> simp [visit,h,r,same]

/-- Per-agent observations are taken when visited. Later entries may have
    changed since confirmation or due to synchronous listeners on earlier agents. -/
def onNotice (listenerReached notified : Bool) (p : String) (atVisit : List Task) :=
  if listenerReached && notified then (calls p atVisit,atVisit.map (visit p)) else ([],atVisit)

/-- A request error executes its finally against the registry mounted then,
    including when its reject callback has just retired the signal or raised.
    No request callback exists when the adapter did not obtain a credential. -/
def afterError (retiredAtFinally : Bool) (p : String) (agents : Option (List Task)) :=
  onNotice true retiredAtFinally p (agents.getD [])

theorem error_calls (retired : Bool) (p : String) (registry : Option (List Task)) (id : Nat) :
    id ∈ (afterError retired p registry).1 ↔ retired = true ∧
      ∃ a ∈ registry.getD [], a.id = id ∧ a.phase = .running ∧ latest a.cached a.unseen = some p := by
  cases retired <;> simp [afterError,onNotice,called_iff]

theorem later_error_keeps_first_reason (p : String) (readAtNotice : List Task) :
    (afterError true p (some (onNotice true true p readAtNotice).2)).2 =
      (onNotice true true p readAtNotice).2 := by
  simp only [afterError,onNotice,Bool.and_self,ite_true,Option.getD_some,List.map_map]
  apply List.map_congr_left
  intro a _
  exact repeat_visit _ _

/-- Successful local signOut publishes the event. When delivery reaches the
    route listener and its traversal returns normally, its direct calls
    are scoped to the latest logged account route; the pre-notice credential
    signal is retired by the publisher's finally after synchronous listeners. -/
theorem published_signout (device token parent target : String) (host : SecretFile.Host)
    (hd : '\n' ∉ device.toList) (ht : SignInExchange.tokenOK token = true)
    (pub : (SecretFile.replace .erase parent target (GrantLogout.deviceFile device) host).finish = .published)
    (sig : AccountFlight.Signals) (nested : List AccountFlight.Event) (done_ : AccountFlight.Balanced nested)
    (listenerReached : Bool) (atVisit : List Task) :
    let file := GrantYamlDocument.document GrantYaml.defaultTag device token
    let notice := AccountFlight.reachesNotice file file parent target true true true true true true host
    let action := onNotice listenerReached notice "deepseek-account" atVisit
    notice = true ∧ sig.current ∈ (AccountFlight.afterSignOut sig nested notice).retired ∧
      (∀ id, id ∈ action.1 ↔ listenerReached = true ∧ ∃ a ∈ atVisit,
        a.id = id ∧ a.phase = .running ∧ latest a.cached a.unseen = some "deepseek-account") ∧
      action.2.map Task.inbox = atVisit.map Task.inbox := by
  intro file notice action
  have removed := GrantLogout.removal_outcome device token parent target true true true true host hd ht
  simp [pub] at removed
  have fired : notice = true := by
    simp [notice,file,AccountFlight.reachesNotice,GrantLogout.cold_with_grant _ _ hd ht,removed]
  refine ⟨fired,by simpa [AccountFlight.afterSignOut,fired] using (AccountFlight.finally_retires_capture sig nested done_).1,?_,?_⟩
  · intro id
    cases listenerReached <;> simp [action,onNotice,fired,called_iff]
  · cases listenerReached with
    | false => simp [action,onNotice]
    | true =>
      simp only [action,onNotice,fired,Bool.and_self,ite_true,List.map_map]
      apply List.map_congr_left
      intro a _
      exact (direct_effect _ a).1

end HarnessSecurity.AccountTasks
