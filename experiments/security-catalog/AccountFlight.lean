import GrantLogout
import «AccountFlightProgram.types»

namespace HarnessSecurity.AccountFlight
open Pure

/-- Each number names one fresh AbortController allocated by this account
    service instance. Nested synchronous event delivery retains the old
    controller on the JS stack until its own finally executes. -/
structure Signals where
  current : Nat := 0
  pending : List Nat := []
  retired : List Nat := []
  deriving Repr

inductive Event | beginNotice | finishNotice deriving DecidableEq, Repr

def step (s : Signals) : Event → Signals
  | .beginNotice => ⟨s.current+1,s.current::s.pending,s.retired⟩
  | .finishNotice => match s.pending with
    | [] => s  -- no active notification to finish
    | old::rest => ⟨s.current,rest,old::s.retired⟩

def run (s : Signals) (events : List Event) := events.foldl step s

def Valid (s : Signals) : Prop :=
  s.pending.Nodup ∧ (∀ n, n ∈ s.pending → n ∉ s.retired) ∧
  ∀ n, n < s.current ↔ n ∈ s.pending ∨ n ∈ s.retired

private theorem step_valid (s : Signals) (ev : Event) (v : Valid s) : Valid (step s ev) := by
  obtain ⟨unique,disjoint,cover⟩ := v
  cases ev with
  | beginNotice =>
    have unused := (cover s.current).not.mp (Nat.lt_irrefl _)
    simp only [step,Valid,List.nodup_cons,List.mem_cons]
    refine ⟨⟨fun h => unused (Or.inl h),unique⟩,?_,?_⟩
    · intro n h
      rcases h with rfl | hp
      · exact fun h => unused (Or.inr h)
      · exact disjoint _ hp
    · intro n
      rw [show n < s.current+1 ↔ n = s.current ∨ n < s.current by omega,cover]
      tauto
  | finishNotice =>
    cases p : s.pending with
    | nil => simpa [step,p,Valid] using (show Valid s from ⟨unique,disjoint,cover⟩)
    | cons old rest =>
      simp [p] at unique
      simp only [step,p,Valid,List.mem_cons]
      refine ⟨unique.2,?_,?_⟩
      · intro n hn hr
        rcases hr with rfl | retired
        · exact unique.1 hn
        · exact disjoint n (by simp [p,hn]) retired
      · intro n
        rw [cover,p,List.mem_cons]
        tauto

private theorem valid_run (s : Signals) (events : List Event) (v : Valid s) : Valid (run s events) := by
  induction events generalizing s with
  | nil => exact v
  | cons e es ih => exact ih _ (step_valid _ _ v)

theorem retired_exact (events : List Event) (id : Nat) :
    let s := run {} events
    id ∈ s.retired ↔ id < s.current ∧ id ∉ s.pending := by
  intro s
  have v : Valid s := valid_run {} events (by simp [Valid])
  obtain ⟨_,distinct,all⟩ := v
  rw [all]
  specialize distinct id
  tauto

theorem retirement_persists (s : Signals) (events : List Event) (id : Nat) (h : id ∈ s.retired) :
    id ∈ (run s events).retired := by
  induction events generalizing s with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e with
    | beginNotice => exact h
    | finishNotice => cases hp : s.pending <;> simp [step,hp,h]

inductive Route | messages | search | web deriving DecidableEq, Repr

def precheck (route : Route) (caller retired : Bool) : Bool :=
  match route with
  | .messages => flightmessagesGate caller retired
  | .search => flightsearchGate caller
  | .web => flightwebGate caller

/-- Captured before awaiting the credential read. Only the account branch
    of the stock authorization service attaches this signal to its result. -/
def handle (captured : Signals) (issued : Authorization.Issued) : Option Nat :=
  if issued.target.kind = "account" then some captured.current else none

def withdrawn (s : Signals) (id : Option Nat) := id.any fun n => s.retired.contains n

structure Boundary where
  calledFetch : Bool
  dispatchEligible : Bool
  signalAbortedLater : Bool
  deriving Repr, BEq

/-- The three instants are the last DSH check, native Fetch's entry check,
    and a later signal observation. Eligibility is evaluated at the two
    source gates. A downstream transport can still fail before dispatch. -/
def boundary (route : Route) (id : Option Nat) (pre native later : Signals)
    (callerPre callerNative callerLater : Bool) : Boundary :=
  let called := precheck route callerPre (withdrawn pre id)
  ⟨called,called && flightNativeGate (callerNative || withdrawn native id),
    callerLater || withdrawn later id⟩

theorem dispatch_eligible_iff (route : Route) (id : Option Nat) (p n l : Signals) (cp cn cl : Bool) :
    (boundary route id p n l cp cn cl).dispatchEligible = true ↔
      precheck route cp (withdrawn p id) = true ∧ cn = false ∧
      ∀ i ∈ id, i ∉ n.retired := by
  cases id <;> simp [boundary,flightNativeGate,withdrawn]

/-- A host continuation may fail or stop after admission. Any observed
    dispatcher entry requires that the credential was live at native entry. -/
def dispatched (b : Boundary) (hostContinued : Bool) := b.dispatchEligible && hostContinued

theorem dispatch_requires_live (route : Route) (id : Option Nat) (p n l : Signals) (cp cn cl host : Bool)
    (sent : dispatched (boundary route id p n l cp cn cl) host = true) :
    cn = false ∧ ∀ i ∈ id, i ∉ n.retired := by
  exact ((dispatch_eligible_iff ..).mp (Bool.and_eq_true_iff.mp sent).1).2

theorem independent_key_keeps_signal (s p n l otherP otherN otherL : Signals) (route : Route)
    (g : Authorization.Issued) (key : g.target.kind = "api-key") (cp cn cl : Bool) :
    boundary route (handle s g) p n l cp cn cl = boundary route none otherP otherN otherL cp cn cl := by
  simp [handle,key,boundary,withdrawn]

/-- Read the file *after* capturing the service's signal. If authorization
    completes after retirement, even a valid returned token carries its old
    signal. The dispatcher cannot receive the request on any of the routes. -/
def authorizedBoundary (captured : Signals) (file : String) (stores : Authorization.Stores)
    (parse : String → Option Authorization.Url) (connect : String → Option Authorization.Connection)
    (req : Authorization.Request) (route : Route) (pre native later : Signals) (cp cn cl : Bool) :=
  match (Authorization.authorize parse connect req (GrantLogout.coldStores stores file)).outcome with
  | .grant g => some (g,boundary route (handle captured g) pre native later cp cn cl)
  | _ => none

theorem inflight_account_stopped (captured s : Signals) (events : List Event)
    (retired : captured.current ∈ s.retired) (file : String) (stores : Authorization.Stores)
    (parse : String → Option Authorization.Url) (connect : String → Option Authorization.Connection)
    (req : Authorization.Request) (route : Route) (pre later : Signals) (cp cn cl : Bool)
    (g : Authorization.Issued) (seen : Boundary)
    (observed : authorizedBoundary captured file stores parse connect req route pre (run s events) later cp cn cl =
      some (g,seen)) (account : g.target.kind = "account") : seen.dispatchEligible = false := by
  unfold authorizedBoundary at observed
  split at observed <;> simp_all
  have stopped := retirement_persists s events captured.current retired
  grind [handle,boundary,withdrawn,flightNativeGate]

/-- Neither a newer controller nor an API-key grant inherits a completed
    publication's cancellation. A listener may already hold a newer handle. -/
theorem completed_history (events : List Event) (nonePending : (run {} events).pending = [])
    (id : Nat) :
    withdrawn (run {} events) (some id) = true ↔ id < (run {} events).current := by
  simp [withdrawn, retired_exact events id, nonePending]

theorem allocations (s : Signals) (events : List Event) :
    (run s events).current = s.current + events.count .beginNotice := by
  induction events generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    change (run (step s e) es).current = _
    rw [ih]
    cases e with
    | beginNotice => simp [step]; omega
    | finishNotice => cases h : s.pending <;> simp [step,h]

/-- If the issuer completes its notifications since capture, one or more
    sign-outs suffice. No premise about the state of a native signal is needed. -/
theorem completed_signout_blocks (before during following : List Event)
    (changed : .beginNotice ∈ during) (settled : (run {} (before ++ during)).pending = [])
    (file : String) (stores : Authorization.Stores) (parse : String → Option Authorization.Url)
    (connect : String → Option Authorization.Connection) (req : Authorization.Request) (route : Route)
    (pre later : Signals) (cp cn cl : Bool) (g : Authorization.Issued) (seen : Boundary)
    (observed : authorizedBoundary (run {} before) file stores parse connect req route pre
      (run (run {} (before ++ during)) following) later cp cn cl = some (g,seen))
    (account : g.target.kind = "account") : seen.dispatchEligible = false := by
  apply inflight_account_stopped _ _ following _ _ _ _ _ _ _ _ _ _ _ _ _ _ observed account
  apply (retired_exact _ _).mpr
  constructor
  · have pos : 0 < during.count .beginNotice := List.count_pos_iff.mpr changed
    simp only [allocations,List.count_append]
    omega
  · simp [settled]

theorem later_abort_preserves_entry_gate (route : Route) (p n l : Signals) (id : Nat)
    (pre : precheck route false (withdrawn p (some id)) = true) (sent : id ∉ n.retired)
    (later : id ∈ l.retired) :
    boundary route (some id) p n l false false false = ⟨true,true,true⟩ := by
  simp only [boundary,pre]
  simp [withdrawn,sent,later,flightNativeGate]

/-- Complete synchronous deliveries performed by listeners before they return
    or throw. Every started nested delivery executes its finally. -/
inductive Balanced : List Event → Prop
  | nil : Balanced []
  | notice {inner tail : List Event} : Balanced inner → Balanced tail →
      Balanced (.beginNotice :: inner ++ .finishNotice :: tail)

private theorem balanced_stack {events : List Event} (safe : Balanced events) (s : Signals) :
    (run s events).pending = s.pending := by
  induction safe generalizing s with
  | nil => rfl
  | @notice inner tail _ _ hi ht =>
    let opened := step s .beginNotice
    let middle := run opened inner
    have stack : middle.pending = s.current :: s.pending := hi opened
    change (run opened (inner ++ .finishNotice :: tail)).pending = s.pending
    rw [show run opened (inner ++ .finishNotice :: tail) =
      run (step middle .finishNotice) tail from List.foldl_append .., ht]
    simp [step,stack]

def delivery (s : Signals) (listeners : List Event) :=
  step (run (step s .beginNotice) listeners) .finishNotice

theorem finally_retires_capture (s : Signals) (listeners : List Event) (complete_ : Balanced listeners) :
    s.current ∈ (delivery s listeners).retired ∧ (delivery s listeners).pending = s.pending := by
  have stack : (run (step s .beginNotice) listeners).pending = s.current :: s.pending :=
    balanced_stack complete_ _
  simp only [step] at stack
  simp [delivery,step,stack]

/-- The default signed-in layout has already been captured. Once signOut has
    passed close/cancel, a present grant must complete local deletion and
    header/revoke setup before the service emits its notice. For an absent
    account record those steps are skipped. -/
def reachesNotice (captured locked parent target : String) (entered ready renderOK afterOK unlockOK setupOK : Bool)
    (host : SecretFile.Host) : Bool :=
  entered && match GrantLogout.coldRead captured with
    | some (_,none) => true
    | some (_,some _) =>
      (GrantLogout.removeLocal locked parent target ready renderOK afterOK unlockOK host).returned && setupOK
    | none => false

def afterSignOut (s : Signals) (listeners : List Event) (notified : Bool) :=
  if notified then delivery s listeners else s

/-- In one result: cold callers lose the account grant, and a credential read
    that started on this controller cannot dispatch after sign-out finishes.
    Later publications, nested listeners and an old read resolving late are
    permitted. A successful server-side revocation is not an input. -/
theorem local_removal_and_inflight (id token parent target : String)
    (host : SecretFile.Host) (hd : '\n' ∉ id.toList) (ht : SignInExchange.tokenOK token = true)
    (published : (SecretFile.replace .erase parent target (GrantLogout.deviceFile id) host).finish = .published)
    (s : Signals) (listeners following : List Event) (complete_ : Balanced listeners)
    (stores : Authorization.Stores) (parse : String → Option Authorization.Url)
    (connect : String → Option Authorization.Connection) (req : Authorization.Request) (route : Route)
    (pre later : Signals) (cp cn cl : Bool) (g : Authorization.Issued) (seen : Boundary) :
    let file := GrantYamlDocument.document GrantYaml.defaultTag id token
    let rem := GrantLogout.removeLocal file parent target true true true true host
    let notified := reachesNotice file file parent target true true true true true true host
    let after_ := afterSignOut s listeners notified
    GrantLogout.coldRead rem.file = some (id,none) ∧ notified = true ∧
      (authorizedBoundary s file stores parse connect req route pre (run after_ following) later cp cn cl =
        some (g,seen) → g.target.kind = "account" → seen.dispatchEligible = false) := by
  intro file rem notified after_
  have removed := GrantLogout.removal_outcome id token parent target true true true true host hd ht
  simp [published] at removed
  have notice : notified = true := by
    simp [notified,file,reachesNotice,GrantLogout.cold_with_grant _ _ hd ht,removed]
  refine ⟨?_,notice,?_⟩
  · simp [rem,file,removed,GrantLogout.cold_device_only _ hd]
  · intro observed account
    have retired : s.current ∈ after_.retired := by
      simpa [after_,afterSignOut,notice] using (finally_retires_capture s listeners complete_).1
    exact inflight_account_stopped s after_ following retired file stores parse connect req route pre later cp cn cl g seen observed account

end HarnessSecurity.AccountFlight
