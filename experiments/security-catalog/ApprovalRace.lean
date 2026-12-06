import PermissionTranslation
import ApprovalLog
import «ApprovalResolutionProgram.types»

namespace HarnessSecurity.ApprovalRace
open Pure PermissionTranslation PermissionBranchAST ApprovalLog Lean

/-- answer and failed mark settlement of the contained answerer chain.
    deliver is the answer.then callback on the signal-bearing path. -/
inductive Event
  | answer (raw : String)
  | failed
  | deliver
  | abort
  deriving DecidableEq, Repr

def Event.value : Event → Option String
  | .answer raw => some (dshNormalAnswer raw)
  | .failed => some raceFailure
  | _ => none

/-- A Promise's first resolution is the one visible to later reactions. -/
def update (candidate : Option String) (event : Event) := candidate.orElse fun _ => event.value

def proposal (signal : Bool) (candidate : Option String) (event : Event) : Option String :=
  if signal then match event with
    | .abort => some raceAbort
    | .deliver => candidate
    | _ => none
  else event.value

def scan (signal : Bool) (candidate : Option String) : List Event → Option String
  | [] => none
  | e :: rest => (proposal signal candidate e).orElse fun _ => scan signal (update candidate e) rest

def decide (signal early : Bool) (policy : String) (events : List Event) :=
  let first := raceInitial signal early policy
  if first = "" then scan signal none events else some first

theorem scan_append (signal : Bool) (pre post : List Event) (candidate : Option String) :
    scan signal candidate (pre ++ post) =
      (scan signal candidate pre).orElse fun _ => scan signal (pre.foldl update candidate) post := by
  induction pre generalizing candidate with
  | nil => rfl
  | cons h tail ih =>
    cases hval : proposal signal candidate h <;> simp [scan,hval,ih]

theorem late_callback_ignored (signal early : Bool) (policy : String) (pre post : List Event) (settled : String)
    (done_ : decide signal early policy pre = some settled) :
    decide signal early policy (pre ++ post) = some settled := by
  by_cases h : raceInitial signal early policy = ""
  · have win : scan signal none pre = some settled := by simpa [decide,h] using done_
    simp [decide,h,scan_append,win]
  · simpa [decide,h] using done_

theorem first_resolution_iff (signal : Bool) (candidate : Option String) (events : List Event) (v : String) :
    scan signal candidate events = some v ↔ ∃ pre e post, events = pre ++ e :: post ∧
      scan signal candidate pre = none ∧ proposal signal (pre.foldl update candidate) e = some v := by
  constructor
  · induction events generalizing candidate with
    | nil => simp [scan]
    | cons e tail ih =>
      intro ok
      cases hit : proposal signal candidate e with
      | some v' =>
        have eq : v' = v := by simpa [scan,hit] using ok
        exact ⟨[],e,tail,rfl,rfl,eq ▸ hit⟩
      | none =>
        obtain ⟨pre,k,post,h,no,settle⟩ := (ih (update candidate e)) (by simpa [scan,hit] using ok)
        exact ⟨e::pre,k,post,by simp [h],by simpa [scan,hit] using no,settle⟩
  · rintro ⟨pre,e,post,rfl,empty,win⟩
    simp [scan_append,empty,scan,win]

private theorem norm_grants (raw : String) : dshNormalAnswer raw = "allowed-once" ↔ raw = "allowed-once" := by
  unfold dshNormalAnswer
  split <;> simp_all

/-- Identify the raw answer, even if later callbacks reported another value. -/
private theorem normalized_sticky (xs : List Event) (v : String) : xs.foldl update (some v) = some v := by
  induction xs with | nil => rfl | cons h tail ih => exact ih

theorem first_normalized_grant (events : List Event) :
    events.foldl update none = some "allowed-once" ↔ ∃ pre post, events = pre ++ .answer "allowed-once" :: post ∧
      ∀ e ∈ pre, e.value = none := by
  constructor
  · induction events with
    | nil => simp
    | cons h tail ih =>
      intro ok
      cases v : h.value with
      | none =>
        obtain ⟨pre,post,parts,quiet⟩ := ih (by simpa [List.foldl_cons,update,v] using ok)
        exact ⟨h::pre,post,by simp [parts],by simpa [v] using quiet⟩
      | some s =>
        have eq : s = "allowed-once" := by simpa [List.foldl_cons,update,v,normalized_sticky] using ok
        have source : h = .answer "allowed-once" := by
          cases h <;> simp_all [Event.value,raceFailure,norm_grants]
        exact ⟨[],tail,by simp [source],by simp⟩
  · rintro ⟨pre,post,rfl,quiet⟩
    have skip : pre.foldl update none = none := by
      induction pre with
      | nil => rfl
      | cons h tail ih =>
        simp only [List.foldl_cons,update,Option.orElse_none,quiet h (by simp)]
        exact ih (fun e mem => quiet e (List.mem_cons_of_mem _ mem))
    rw [List.foldl_append,skip]
    simpa [List.foldl_cons,update,Event.value,dshNormalAnswer] using normalized_sticky post "allowed-once"

/-- A signal-bearing ask can grant only at a delivery of its own normalized
    answer. Aborting after that delivery cannot revoke the settled outcome. -/
theorem signal_grant_iff (early : Bool) (policy : String) (events : List Event) :
    decide true early policy events = some "allowed-once" ↔ early = false ∧ policy ≠ "never" ∧
    ∃ pre post, events = pre ++ .deliver :: post ∧ scan true none pre = none ∧
      pre.foldl update none = some "allowed-once" := by
  by_cases earlyAbort : early = true
  · simp [decide,raceInitial,earlyAbort]
  have zero : early = false := Bool.eq_false_iff.mpr earlyAbort
  by_cases never : policy = "never"
  · simp [decide,raceInitial,zero,never]
  rw [show decide true early policy events = scan true none events by simp [decide,raceInitial,zero,never]]
  simp only [zero,true_and]
  rw [first_resolution_iff]
  constructor
  · rintro ⟨pre,e,post,h,n,v⟩
    cases e with
    | deliver => exact ⟨never,pre,post,h,n,v⟩
    | answer _ | failed | abort => simp [proposal,raceAbort] at v
  · rintro ⟨_,pre,post,h,n,v⟩
    exact ⟨pre,.deliver,post,h,n,v⟩

private theorem unsigned_fold (events : List Event) :
    scan false none events = events.foldl update none := by
  induction events with
  | nil => rfl
  | cons h tail ih =>
    cases v : h.value <;> simp [scan,proposal,update,v,normalized_sticky,ih]

theorem unsigned_grant_iff (early : Bool) (policy : String) (events : List Event) :
    decide false early policy events = some "allowed-once" ↔ policy ≠ "never" ∧
      ∃ pre post, events = pre ++ .answer "allowed-once" :: post ∧ ∀ e ∈ pre, e.value = none := by
  by_cases h : policy = "never"
  · simp [decide,raceInitial,h]
  · simp [decide,raceInitial,h,unsigned_fold,first_normalized_grant]

/-- asked must already exist before a decision can be published. No result is
    handed back by the service on a pending race or failed decision append. -/
def publish (log middle : List Json) (a : Ask) (ta td : Json) (turn askOK decidedOK : Bool)
    (settled : Option String) : List Json × Option String :=
  if !(turn && askOK) then (log,none) else
    let prefixLog := log ++ [askedRow a log.length ta] ++ middle
    match settled with
    | none => (prefixLog,none)
    | some v => if decidedOK then (prefixLog ++ [decidedRow a.id v prefixLog.length td],some v) else (prefixLog,none)

theorem agrees_with_audit (log middle : List Json) (a : Ask) (q : Approval.Question) (ta td : Json)
    (turn askOK decidedOK : Bool) :
    publish log middle a ta td turn askOK decidedOK (some (outcome q)) =
    ApprovalLog.run log middle a q ta td turn askOK decidedOK := by
  rfl

theorem published_iff (log middle : List Json) (a : Ask) (ta td : Json) (turn askOK decidedOK : Bool)
    (settled : Option String) (v : String) :
    (publish log middle a ta td turn askOK decidedOK settled).2 = some v ↔
      turn = true ∧ askOK = true ∧ decidedOK = true ∧ settled = some v := by
  cases settled <;> cases turn <;> cases askOK <;> cases decidedOK <;> simp [publish]

/-- From the service reply through the independently extracted prepare tree.
    none covers a still-pending request or one that threw before returning. -/
def dispatch (service agent : Bool) (returned : Option String) (guardDenied caller late : Bool) : Bool :=
  let raw := returned.getD ""
  let kind := arKind service agent raw
  if kind = "throw" then false else
    let sample := dshInputs kind guardDenied caller (arCancelled service agent raw) late
    (evalTotal dshAfterResolution sample == some "dispatch")

theorem dispatch_iff (service agent : Bool) (returned : Option String) (guardDenied caller late : Bool) :
    dispatch service agent returned guardDenied caller late = true ↔ service = true ∧ agent = true ∧
    returned = some "allowed-once" ∧ guardDenied = false ∧ late = false := by
  cases service <;> cases agent <;> cases returned with
  | none => simp [dispatch,dsh_prepare_agrees,arKind,arCancelled,Pure.dshPrepare]
  | some raw =>
    by_cases a : raw = "allowed-once" <;> by_cases r : raw = "rejected" <;>
      by_cases c : raw = "cancelled" <;> by_cases u : raw = "unavailable" <;>
      simp_all [dispatch,dsh_prepare_agrees,arKind,arCancelled,Pure.dshPrepare]
    all_goals grind

/-- The dispatch tag on a signalled ask connects to both concrete resolver
    order and the two successful appends on the captured session. -/
theorem asked_dispatch_iff (log middle : List Json) (a : Ask) (ta td : Json)
    (turn askOK decidedOK service agent early guardDenied caller late : Bool)
    (policy : String) (events : List Event) :
    let published := publish log middle a ta td turn askOK decidedOK (decide true early policy events)
    dispatch service agent published.2 guardDenied caller late = true ↔
      service = true ∧ agent = true ∧ turn = true ∧ askOK = true ∧ decidedOK = true ∧
      guardDenied = false ∧ late = false ∧ early = false ∧ policy ≠ "never" ∧
      ∃ pre post, events = pre ++ .deliver :: post ∧ scan true none pre = none ∧
        pre.foldl update none = some "allowed-once" := by
  dsimp only
  rw [dispatch_iff,published_iff,signal_grant_iff]
  tauto

theorem dispatched_audit_pair (log middle : List Json) (a : Ask) (ta td : Json)
    (turn askOK decidedOK service agent early signal guardDenied caller late : Bool)
    (policy : String) (events : List Event) :
    let published := publish log middle a ta td turn askOK decidedOK (decide signal early policy events)
    dispatch service agent published.2 guardDenied caller late = true →
      published.1 = log ++ [askedRow a log.length ta] ++ middle ++
        [decidedRow a.id "allowed-once" (log.length+1+middle.length) td] := by
  dsimp only
  intro body
  have ret := ((dispatch_iff ..).mp body).2.2.1
  obtain ⟨opened,asked,decided,settled⟩ := (published_iff ..).mp ret
  simp [publish,opened,asked,decided,settled,Nat.add_comm,Nat.add_left_comm]

/-- Link the first raw grant to the delivered resolver rather than trusting a
    winner flag. Both prefixes refer to this request's callback history. -/
theorem dispatched_answer_origin (log middle : List Json) (a : Ask) (ta td : Json)
    (turn askOK decidedOK service agent early guardDenied caller late : Bool)
    (policy : String) (events : List Event)
    (entered : dispatch service agent
      (publish log middle a ta td turn askOK decidedOK (decide true early policy events)).2
      guardDenied caller late = true) :
    ∃ before between after, events = (before ++ .answer "allowed-once" :: between) ++ .deliver :: after ∧
      (∀ e ∈ before, e.value = none) ∧ scan true none (before ++ .answer "allowed-once" :: between) = none := by
  have won := (asked_dispatch_iff log middle a ta td turn askOK decidedOK service agent early
    guardDenied caller late policy events).mp entered
  obtain ⟨_,_,_,_,_,_,_,_,_,pre,after,order,pending,candidate⟩ := won
  obtain ⟨before,between,split,quiet⟩ := (first_normalized_grant pre).mp candidate
  exact ⟨before,between,after,by simpa [split] using order,quiet,by simpa [split] using pending⟩

theorem missing_route (outcome : String) (service agent : Bool) (missing : service = false ∨ agent = false) :
    arKind service agent outcome = "deny" ∧ arCode service agent outcome = "APPROVAL_UNAVAILABLE" ∧
      arCancelled service agent outcome = false := by
  rcases missing with h | h <;> cases service <;> cases agent <;> simp_all [arKind,arCode,arCancelled]

/-- A cancelled answerer outcome and a cancelled caller signal are distinct
    observations. The prepared error code records the second only when both hold. -/
theorem cancelled_receipt (caller : Bool) :
    arKind true true "cancelled" = "deny" ∧
    arDeniedCode caller (arCancelled true true "cancelled") (arCode true true "cancelled") =
      (if caller then "ABORTED_BEFORE_DISPATCH" else "APPROVAL_CANCELLED") := by
  cases caller <;> decide

end HarnessSecurity.ApprovalRace
