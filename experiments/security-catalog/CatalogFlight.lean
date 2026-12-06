import ModelListing
import GrantLogout
import «CatalogFlightProgram.types»

namespace HarnessSecurity.CatalogFlight
open Authorization ModelListing Pure

/-- A run promise and its request controller are both freshly allocated by
    start. The id labels that pair; generation is the number read by then. -/
structure Ticket where
  id : Nat
  generation : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where
  cache : Cache := {}
  next : Nat := 0
  controller : Option Nat := none
  aborted : List Nat := []
  deriving Repr

structure Env where
  origin : String
  digest : Headers → String
  attribution : Headers

structure Admission where
  state : State
  ticket : Option Ticket
  http : Option Http

def abortCurrent (s : State) := s.controller.toList ++ s.aborted

/-- This is the rescope decision taken after credential lookup returns. An
    absent credential, rejected lookup, and abandoned caller have distinct effects. -/
def moves (s : Cache) (e : Env) (reply : Authorization.Reply Issued) (callerStopped : Bool) : Bool :=
  !callerStopped && !s.closed && match reply with
  | .failed _ => false
  | .absent => s.scope.isSome
  | .grant g => s.scope != some (endpoint e.origin ++ "\n" ++ e.digest g.headers)

def enter (s : State) (e : Env) (reply : Authorization.Reply Issued) (age maxAge : Int) (callerStopped : Bool) : Admission :=
  let (c,h) := view s.cache e.origin reply e.digest e.attribution s.next age maxAge callerStopped
  let dead := if moves s.cache e reply callerStopped then abortCurrent s else s.aborted
  match h with
  | none => ⟨{s with cache := c, aborted := dead},none,none⟩
  | some http => ⟨⟨c,s.next+1,some s.next,dead⟩,some ⟨s.next,c.generation⟩,some http⟩

/-- The caller may abandon the shared promise. The deadline passed to the
    loader follows the controller stored on the cache, with an optional timer. -/
def loadAborted (s : State) (ticket : Ticket) (timeoutMs : Int) (timerFired : Bool) :=
  s.aborted.contains ticket.id || (!listingTimerOff timeoutMs && timerFired)

def offered (s : State) (models : Nat → List String) :=
  if listingHideModels s.cache.scope.isSome then [] else s.cache.listing.toList.flatMap models

inductive Event
  | access (e : Env) (reply : Authorization.Reply Issued) (age maxAge : Int) (callerStopped : Bool)
  | settle (job : Ticket) (answer : Option Nat)
  | clean (job : Ticket)
  | invalidate | dispose

def step (s : State) : Event → State
  | .access e r age maxAge stop => (enter s e r age maxAge stop).state
  | .settle j v => {s with cache := complete s.cache j.generation v}
  | .clean j => {s with cache := cleanup s.cache j.id}
  | .invalidate => {s with cache := rescope s.cache s.cache.scope, aborted := abortCurrent s}
  | .dispose => {s with cache := ModelListing.dispose s.cache, aborted := abortCurrent s}

def runEvents (s : State) (events : List Event) := events.foldl step s

private def stamp (c : Cache) := min c.generation (2^53)

/-- This bound also works across saturation of the JS Number counter. -/
private theorem grow (c : Cache) : stamp c ≤ min (bump c.generation) (2^53) := by
  simp only [stamp,bump]; omega

private theorem align_grows (c : Cache) (scope : Option String) : stamp c ≤ stamp (align c scope) := by
  unfold align; split
  · exact Nat.le_refl _
  · exact grow c

private theorem view_grows (c : Cache) (e : Env) (r : Authorization.Reply Issued) (j : Nat) (age maxAge : Int) (stop : Bool) :
    stamp c ≤ stamp (view c e.origin r e.digest e.attribution j age maxAge stop).1 := by
  unfold view
  split
  · exact Nat.le_refl _
  cases r with
  | failed => exact Nat.le_refl _
  | absent => exact align_grows _ _
  | grant g =>
    dsimp only
    split
    · apply Nat.le_trans (align_grows c _); apply grow
    · exact align_grows _ _

private theorem step_grows (s : State) (ev : Event) : stamp s.cache ≤ stamp (step s ev).cache := by
  cases ev with
  | access e r age maxAge stop =>
    have h := view_grows s.cache e r s.next age maxAge stop
    simp only [step,enter]
    split <;> exact h
  | invalidate | dispose => exact grow _
  | settle j ans => simp only [step,complete]; split <;> exact Nat.le_refl _
  | clean j => simp only [step,cleanup]; split <;> exact Nat.le_refl _

private theorem run_grows (s : State) (events : List Event) : stamp s.cache ≤ stamp (runEvents s events).cache := by
  induction events generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (step_grows s e) (ih _)

theorem started_here (s : State) (env : Env) (r : Authorization.Reply Issued) (age maxAge : Int) (stop : Bool)
    (j : Ticket) (start : (enter s env r age maxAge stop).ticket = some j) :
    let next := (enter s env r age maxAge stop).state
    j.id = s.next ∧ j.generation = next.cache.generation ∧ next.controller = some j.id ∧ next.next = j.id+1 := by
  simp only [enter] at start ⊢
  split at start <;> simp_all
  grind

private def stock (key : String → Authorization.Reply String) : Stores :=
  ⟨key,⟨true,false,false,catalogDefaultOrigin,AccountRoute.platform,.absent⟩,fun _ => false⟩

/-- At the fixed stock endpoints both the connection base and /models have
    the same parsed WHATWG origin and hostname, with empty userinfo. -/
def coldAuthorization (file : String) (key : String → Authorization.Reply String) :=
  let parse := fun (url : String) => if url = catalogDefaultOrigin ∨ url = endpoint catalogDefaultOrigin then
    some (⟨catalogDefaultOrigin,"","","api.deepseek.com"⟩ : Url) else none
  (grant .account catalogDefaultOrigin parse ⟨catalogDefaultOrigin,"DEEPSEEK_API_KEY"⟩
    (GrantLogout.coldStores (stock key) file)).outcome

theorem no_catalog_grant_after_delete (id : String) (hd : '\n' ∉ id.toList) (key : String → Authorization.Reply String) :
    coldAuthorization (GrantLogout.deviceFile id) key = .absent := by
  simp only [coldAuthorization,GrantLogout.coldStores,GrantLogout.cold_device_only _ hd]
  simp [grant,grantAt,authorize,candidates,stock,requestAt,kind,authBillingOrder,
    dshAcceptedKinds,catalogAccountKind,catalogAccountAccepts,List.filterMap,Array.filter]
  rfl

theorem signed_out_view (s : State) (scope id : String) (key : String → Authorization.Reply String) (env : Env)
    (age maxAge : Int) (hd : '\n' ∉ id.toList) (active : s.cache.scope = some scope)
    (live : s.cache.closed = false) :
    let r := enter s env (coldAuthorization (GrantLogout.deviceFile id) key) age maxAge false
    r.http = none ∧ r.ticket = none ∧ r.state =
      {s with cache := rescope s.cache none, aborted := abortCurrent s} := by
  simp [enter,no_catalog_grant_after_delete _ hd,view,moves,live,align,active]

theorem shared_load_cancelled (s : State) (j : Ticket) (owner : s.controller = some j.id)
    (scope id : String) (key : String → Authorization.Reply String) (env : Env) (age maxAge ms : Int)
    (hd : '\n' ∉ id.toList) (active : s.cache.scope = some scope) (live : s.cache.closed = false) :
    let next := (enter s env (coldAuthorization (GrantLogout.deviceFile id) key) age maxAge false).state
    (∀ timer, loadAborted next j ms timer = true) ∧ (∀ models, offered next models = []) := by
  intro next
  have eq := (signed_out_view s scope id key env age maxAge hd active live).2.2
  simp [next,eq,loadAborted,abortCurrent,owner,offered,rescope,listingHideModels]

/-- Testimony of the run itself: after a change of credential scope advances
    past its captured generation, no later history can make its success or
    failure update the cache again. -/
theorem stale_callback (s : State) (events : List Event) (j : Ticket) (answer : Option Nat)
    (older : j.generation < min s.cache.generation (2^53)) :
    let next := runEvents s events
    step next (.settle j answer) = next := by
  intro next
  have bound := Nat.lt_of_lt_of_le older (run_grows s events)
  have diff : j.generation ≠ next.cache.generation :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le bound (Nat.min_le_left _ _))
  simp [step, obsolete_settlement _ _ _ diff]

/-- The source compares promise *objects*. Ids below next already belong to
    earlier allocations and cannot become the id of a new run. -/
private def Released (s : State) (id : Nat) := id < s.next ∧ s.cache.busy ≠ some id

private theorem align_busy (c : Cache) (scope : Option String) (id : Nat) (gone : c.busy ≠ some id) :
    (align c scope).busy ≠ some id := by
  unfold align; split
  · exact gone
  · simp [rescope]

private theorem never_reuses (s : State) (ev : Event) (id : Nat) (old : Released s id) :
    Released (step s ev) id := by
  obtain ⟨fresh,gone⟩ := old
  cases ev with
  | invalidate => simp [Released,step,rescope,fresh]
  | dispose => exact ⟨fresh,gone⟩
  | clean j =>
    simp only [Released, step,cleanup]
    split <;> simp_all
  | settle j v =>
    simp only [Released,step,complete]
    split <;> exact ⟨fresh,gone⟩
  | access e r age maxAge stop =>
    have kept : (view s.cache e.origin r e.digest e.attribution s.next age maxAge stop).1.busy ≠ some id := by
      unfold view
      split
      · exact gone
      cases r with
      | failed => exact gone
      | absent => exact align_busy _ _ _ gone
      | grant g =>
        dsimp only
        split
        · simp [Nat.ne_of_gt fresh]
        · exact align_busy _ _ _ gone
    simp only [step,enter,Released]
    split
    · exact ⟨fresh,kept⟩
    · exact ⟨Nat.lt_succ_of_lt fresh,kept⟩

private theorem released_run (s : State) (es : List Event) (id : Nat) (h : Released s id) :
    Released (runEvents s es) id := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (never_reuses _ _ _ h)

theorem old_finally_preserves_new_run (s : State) (es : List Event) (j : Ticket)
    (fresh : j.id < s.next) (gone : s.cache.busy ≠ some j.id) :
    let after_ := runEvents s es
    step after_ (.clean j) = after_ := by
  have kept := (released_run s es j.id ⟨fresh,gone⟩).2
  simp [step,cleanup_owns_promise _ _ kept]

theorem joins_one_load (s : State) (e : Env) (g : Issued) (age maxAge : Int) (job : Nat)
    (same : s.cache.scope = some (endpoint e.origin ++ "\n" ++ e.digest g.headers))
    (busy : s.cache.busy = some job) (stop : Bool) :
    enter s e (.grant g) age maxAge stop = ⟨s,none,none⟩ := by
  simp [enter,pending_same_scope_no_send _ _ _ _ _ _ _ _ _ _ same busy,moves,same]

/-- The account file has been replaced, and a new view actually reads those
    bytes. Old jobs are the ones started no later than the current generation.
    Their then and finally callbacks can arrive independently, even after a new
    login, a fresh request, or disposal. -/
theorem removed_grant_catalog (id token parent target scope : String) (hd : '\n' ∉ id.toList)
    (valid : SignInExchange.tokenOK token = true) (host : SecretFile.Host)
    (published : (SecretFile.replace .erase parent target (GrantLogout.deviceFile id) host).finish = .published)
    (post unlock : Bool) (s : State) (e : Env) (key : String → Authorization.Reply String)
    (age maxAge : Int) (active : s.cache.scope = some scope) (live : s.cache.closed = false)
    (advance : s.cache.generation < 2^53) :
    let file := GrantYamlDocument.document GrantYaml.defaultTag id token
    let erased := GrantLogout.removeLocal file parent target true true post unlock host
    let a := enter s e (coldAuthorization erased.file key) age maxAge false
    a.http = none ∧ (∀ models, offered a.state models = []) ∧
      (∀ j : Ticket, j.id < s.next → j.generation ≤ s.cache.generation →
        ∀ es answer, step (runEvents a.state es) (.settle j answer) = runEvents a.state es ∧
          step (runEvents a.state es) (.clean j) = runEvents a.state es) := by
  intro file erased a
  have removed := GrantLogout.removal_outcome id token parent target true true post unlock host hd valid
  simp [published] at removed
  have disk : erased.file = GrantLogout.deviceFile id := by simp [erased,file,removed]
  have clear := signed_out_view s scope id key e age maxAge hd active live
  have eq : a.state = {s with cache := rescope s.cache none, aborted := abortCurrent s} := by
    simpa only [a,disk] using clear.2.2
  refine ⟨by simpa only [a,disk] using clear.1, ?_, ?_⟩
  · simp [eq,offered,rescope,listingHideModels]
  · intro j earlier saved es answer
    have older : j.generation < min a.state.cache.generation (2^53) := by
      simp only [eq,rescope,bump]; omega
    exact ⟨stale_callback a.state es j answer older,old_finally_preserves_new_run _ _ _
      (by simpa only [eq] using earlier) (by simp [eq,rescope])⟩

private theorem next_monotone (s : State) (es : List Event) : s.next ≤ (runEvents s es).next := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons ev es ih =>
    apply Nat.le_trans _ (ih (step s ev))
    cases ev with
    | access e r age maxAge stop =>
      simp only [step, enter]
      split <;> simp
    | _ => exact Nat.le_refl _

private theorem sent_bounded (c : Cache) (e : Env) (r : Authorization.Reply Issued) (job : Nat)
    (age maxAge : Int) (stop : Bool)
    (sent : (view c e.origin r e.digest e.attribution job age maxAge stop).2 ≠ none) :
    (view c e.origin r e.digest e.attribution job age maxAge stop).1.generation ≤ 2^53 := by
  unfold view at sent ⊢
  split at sent
  · exact False.elim (sent rfl)
  · rename_i live
    rw [ite_eq_right live]
    cases r with
    | absent | failed => exact False.elim (sent rfl)
    | grant g =>
      dsimp only at sent ⊢
      split at sent
      · rename_i loading
        rw [ite_eq_left loading]
        exact Nat.min_le_right _ _
      · exact False.elim (sent rfl)

/-- Both bounds required for a historical callback follow from allocation by
    a real view and the intervening events; no bound on the history length. -/
theorem ticket_history (s : State) (e : Env) (r : Authorization.Reply Issued) (age maxAge : Int)
    (stop : Bool) (j : Ticket) (es : List Event)
    (started : (enter s e r age maxAge stop).ticket = some j) :
    let next := (enter s e r age maxAge stop).state
    j.id < (runEvents next es).next ∧ j.generation ≤ (runEvents next es).cache.generation := by
  intro next
  obtain ⟨_,allocated,_,counter⟩ := started_here _ _ _ _ _ _ _ started
  have exactStamp : stamp next.cache = j.generation := by
    have cap : next.cache.generation ≤ 2^53 := by
      have fired : (view s.cache e.origin r e.digest e.attribution s.next age maxAge stop).2 ≠ none := by
        intro missed
        simp [enter,missed] at started
      have upper := sent_bounded s.cache e r s.next age maxAge stop fired
      simp only [next,enter]; split <;> exact upper
    exact (Nat.min_eq_left cap).trans allocated.symm
  refine ⟨Nat.lt_of_lt_of_le (by rw [show next.next = j.id+1 from counter]; omega) (next_monotone next es),?_⟩
  rw [← exactStamp]
  exact Nat.le_trans (run_grows next es) (Nat.min_le_left _ _)

/-- A real earlier request and any subsequent cache history. A usable cold
    read of the signed-out file removes its listing and blocks stale callbacks,
    including late cleanup during an independently authorized replacement. -/
theorem historical_load_after_logout (s : State) (env : Env) (r : Authorization.Reply Issued)
    (age maxAge : Int) (stop : Bool) (j : Ticket) (between later : List Event)
    (started : (enter s env r age maxAge stop).ticket = some j)
    (device token parent target scope : String) (host : SecretFile.Host)
    (hd : '\n' ∉ device.toList) (valid : SignInExchange.tokenOK token = true)
    (published : (SecretFile.replace .erase parent target (GrantLogout.deviceFile device) host).finish = .published)
    (post unlock : Bool) (key : String → Authorization.Reply String) (answer : Option Nat) :
    let current := runEvents (enter s env r age maxAge stop).state between
    let oldFile := GrantYamlDocument.document GrantYaml.defaultTag device token
    let removed := GrantLogout.removeLocal oldFile parent target true true post unlock host
    let a := enter current env (coldAuthorization removed.file key) age maxAge false
    current.cache.scope = some scope → current.cache.closed = false → current.cache.generation < 2^53 →
      a.http = none ∧ (∀ models, offered a.state models = []) ∧
      step (runEvents a.state later) (.settle j answer) = runEvents a.state later ∧
      step (runEvents a.state later) (.clean j) = runEvents a.state later := by
  intro current oldFile removed a active live advances
  have origin := ticket_history s env r age maxAge stop j between started
  have cleared := removed_grant_catalog device token parent target scope hd valid host published post unlock
    current env key age maxAge active live advances
  exact ⟨cleared.1,cleared.2.1,cleared.2.2 j origin.1 origin.2 later answer⟩

end HarnessSecurity.CatalogFlight
