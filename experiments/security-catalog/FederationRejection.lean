import FederationTokenCache

namespace HarnessSecurity.FederationRejection
open FederationTokenCache

/-- One failed HTTP response, with the Fetch-normalized x-should-retry header.
    The empty string represents absence (both take the fallback branch). -/
structure Failure where
  status : Int
  hint : String := ""
  deriving Repr, DecidableEq

def afterHttp (s : State) (f : Failure) (hasCache used marked : Bool) : State :=
  if Pure.fcInvalidate401 f.status hasCache used marked then step s .invalidate else s

def sdkReissues (suggested : Bool) : Bool := decide (0 < Pure.fcSdkBudget) && suggested

/-- Entering another Pi Messages attempt after a typed HTTP failure, assuming
    the non-aborted callback and the backoff both return normally. -/
def outerReissues (f : Failure) (budget : Nat) : Bool :=
  decide (0 < budget) && Pure.fcHttpRetry f.hint f.status

/-- Consumed prefix of HTTP failures (success or transport interruption ends
    the supplied trace). Each continuation creates fresh SDK request flags. -/
def observed (budget : Nat) : List Failure → List Failure
  | [] => []
  | f :: fs => f :: (if outerReissues f budget then observed (budget-1) fs else [])

theorem sdk_no_reissue (suggested : Bool) : sdkReissues suggested = false := by
  rfl

theorem http401_retry_iff (hint : String) (budget : Nat) :
    outerReissues ⟨401,hint⟩ budget = true ↔ 0 < budget ∧ hint = "true" := by
  simp [outerReissues,Pure.fcHttpRetry]

theorem attempts_bound (budget : Nat) (fs : List Failure) :
    (observed budget fs).length ≤ budget+1 := by
  induction fs generalizing budget with
  | nil => simp [observed]
  | cons f fs ih =>
    simp only [observed]
    split
    next take =>
      have pos : 0 < budget := by simpa [outerReissues] using (Bool.and_eq_true_iff.mp take).1
      simpa using (show (observed (budget-1) fs).length + 1 ≤ budget+1 by
        have := ih (budget-1); omega)
    next => simp

theorem first_401_stops (hint : String) (budget : Nat) (rest : List Failure)
    (stop : budget = 0 ∨ hint ≠ "true") :
    observed budget (⟨401,hint⟩ :: rest) = [⟨401,hint⟩] := by
  have off : outerReissues ⟨401,hint⟩ budget = false := by
    cases h : outerReissues ⟨401,hint⟩ budget <;> simp_all [http401_retry_iff]
  simp [observed,off]

/-- Callbacks already in flight may publish a value after invalidation.
    Neither their settlement nor a second invalidation consumes nextForce. -/
def isRead : Event → Bool
  | .read .. => true
  | _ => false

private theorem retains_force (s : State) (ops : List Event)
    (force : s.forced = true) (quiet : ∀ e ∈ ops, isRead e = false) :
    (ops.foldl step s).forced = true := by
  induction ops generalizing s with
  | nil => exact force
  | cons op rest ih =>
    apply ih
    · have noRead := quiet op (by simp)
      cases op with
      | read => simp [isRead] at noRead
      | invalidate => rfl
      | settle n val => simp [step]; split <;> exact force
    · exact fun e he => quiet e (List.mem_cons_of_mem _ he)

/-- For the first subsequent read of the rejected auth state, regardless of
    other clones' cache operations on other states, force a new provider call
    even when a previous promise just installed a token or is still pending. -/
theorem rejected_next_read (s : State) (hint : String) (owner : Nat)
    (ops : List (Nat × Event)) (r : Option Int) (elapsed : Int)
    (quiet : ∀ e ∈ forOwner owner ops, isRead e = false) :
    let invalid := afterHttp s ⟨401,hint⟩ true true false
    let before := (forOwner owner ops).foldl step invalid
    let action := get before r elapsed
    (action.answer,action.started) = (.waitFor before.next,some (before.next,true)) := by
  dsimp only
  let invalid := afterHttp s ⟨401,hint⟩ true true false
  have force := retains_force invalid (forOwner owner ops) (by rfl) quiet
  have receipt := mandatory_receipt ((forOwner owner ops).foldl step invalid) r elapsed (Or.inl force)
  simpa [force,invalid] using receipt

/-- A post-rejection Messages call that obtains a token from this read must
    take the successful settlement of its own freshly forced promise. -/
theorem rejected_token_origin (s : State) (hint : String) (owner : Nat)
    (ops : List (Nat × Event)) (r : Option Int) (elapsed : Int) (future : List Event)
    (quiet : ∀ e ∈ forOwner owner ops, isRead e = false) (v : String) :
    let before := (forOwner owner ops).foldl step (afterHttp s ⟨401,hint⟩ true true false)
    let action := get before r elapsed
    readResult action future = some (some v) ↔ ∃ pre rest,
      future = pre ++ .settle before.next (some v) :: rest ∧
      firstReply action.nextState before.next pre = none ∧
      before.next ∈ (pre.foldl step action.nextState).live := by
  dsimp only
  have ans := congrArg Prod.fst (rejected_next_read s hint owner ops r elapsed quiet)
  dsimp only [Prod.fst] at ans
  simp only [readResult,ans]
  exact first_reply_iff ..

/-- Deliver the HTTP error to the client that owns the outstanding request.
    Changing the Pi module slot does not retarget the SDK response callback. -/
def deliver (table : Table) (client : FederationClient.Parent) (f : Failure) : Table :=
  fun id => if id = client.generation then afterHttp (table id) f true true false else table id

theorem late_401_after_switch (old current : FederationClient.Parent)
    (builds : List (Option FederationClient.Request))
    (replaced : ∃ q, some q ∈ builds ∧ q ≠ old.owner)
    (slot : FederationClient.history (some old) builds = some current)
    (table : Table) (hint : String) (future : List (Nat × Event)) :
    (future.foldl routed (deliver table old ⟨401,hint⟩)) current.generation =
      (future.foldl routed table) current.generation := by
  obtain ⟨q,hq,diff⟩ := replaced
  have separate : current.generation ≠ old.generation := by
    intro same
    have retained := (FederationClient.retained_iff old builds).mp (by simp [slot,same])
    exact diff (retained q hq)
  apply other_instances_private
  · simp [deliver,separate]
  · rfl

/-- An actual Authorization header at the stock request-construction boundary.
    A rejection or pending promise, removed header, or invalid header value
    cannot supply a bearer credential here. -/
def bearerAfter (action : Read) (future : List Event)
    (later : List (String × Option String)) : Option String := do
  let result ← readResult action future
  let token ← result
  let header ← PiFederation.messageAuthorization token later
  header

theorem rejected_bearer_iff (s : State) (hint : String) (owner : Nat)
    (ops : List (Nat × Event)) (r : Option Int) (elapsed : Int) (future : List Event)
    (quiet : ∀ e ∈ forOwner owner ops, isRead e = false)
    (later : List (String × Option String)) (stock : ∀ row ∈ later, row.1 ≠ "authorization")
    (wire : String) :
    let before := (forOwner owner ops).foldl step (afterHttp s ⟨401,hint⟩ true true false)
    let action := get before r elapsed
    bearerAfter action future later = some wire ↔ ∃ token pre rest,
      future = pre ++ .settle before.next (some token) :: rest ∧
      firstReply action.nextState before.next pre = none ∧
      before.next ∈ (pre.foldl step action.nextState).live ∧
      FilesTransport.headerValue ("Bearer " ++ token) = some wire := by
  dsimp only
  let before := (forOwner owner ops).foldl step (afterHttp s ⟨401,hint⟩ true true false)
  let action := get before r elapsed
  change bearerAfter action future later = some wire ↔ _
  have origin := rejected_token_origin s hint owner ops r elapsed future quiet
  constructor
  · intro h
    cases done : readResult action future with
    | none => simp [bearerAfter,done] at h
    | some result =>
      cases result with
      | none => simp [bearerAfter,done] at h
      | some token =>
        obtain ⟨pre,rest,hp,hn,hl⟩ := (origin token).mp done
        refine ⟨token,pre,rest,hp,hn,hl,?_⟩
        cases hv : FilesTransport.headerValue ("Bearer " ++ token) with
        | none => simp [bearerAfter,done,PiFederation.stock_message_bearer token later stock,hv] at h
        | some value => simpa [bearerAfter,done,PiFederation.stock_message_bearer token later stock,hv] using h
  · rintro ⟨token,pre,rest,hp,hn,hl,header⟩
    have done : readResult action future = some (some token) :=
      (origin token).mpr ⟨pre,rest,hp,hn,hl⟩
    simp [bearerAfter,done,PiFederation.stock_message_bearer token later stock,header]

/-- The default Messages dispatch and its admitted Fetch redirect sequence.
    The caller supplies the serialized public request body and normalized
    model origin. An absent bearer produces no credential-carrying initial hop. -/
def sends (origin : PiRedirect.Origin) (body : String) (auth : Option String)
    (replies : List PiRedirect.Reply) : List PiRedirect.Hop :=
  auth.toList.flatMap fun header =>
    PiRedirect.hops ⟨⟨origin,Pure.fcMessagesPath⟩,Pure.fcMessagesVerb,some header,some body⟩
      Pure.piRedirectLimit.toNat replies

theorem rejected_dispatch_origin (s : State) (hint : String) (owner : Nat)
    (ops : List (Nat × Event)) (r : Option Int) (elapsed : Int) (future : List Event)
    (quiet : ∀ e ∈ forOwner owner ops, isRead e = false)
    (later : List (String × Option String)) (stock : ∀ row ∈ later, row.1 ≠ "authorization")
    (origin : PiRedirect.Origin) (body : String) (replies : List PiRedirect.Reply)
    (hop : PiRedirect.Hop) (wire : String) :
    let before := (forOwner owner ops).foldl step (afterHttp s ⟨401,hint⟩ true true false)
    let action := get before r elapsed
    hop ∈ sends origin body (bearerAfter action future later) replies → hop.auth = some wire →
      hop.target.origin = origin ∧ ∃ token pre rest,
        future = pre ++ .settle before.next (some token) :: rest ∧
        firstReply action.nextState before.next pre = none ∧
        before.next ∈ (pre.foldl step action.nextState).live ∧
        FilesTransport.headerValue ("Bearer " ++ token) = some wire := by
  dsimp only
  intro sent carries
  obtain ⟨v,hv,mem⟩ := List.mem_flatMap.mp sent
  have first := Option.mem_toList.mp hv
  let start : PiRedirect.Hop := ⟨⟨origin,Pure.fcMessagesPath⟩,Pure.fcMessagesVerb,some v,some body⟩
  have bound : PiRedirect.within origin v start := by simp [start,PiRedirect.within]
  obtain ⟨dst,rfl⟩ := PiRedirect.all_hops_bound _ _ _ _ _ bound hop mem wire carries
  exact ⟨dst,(rejected_bearer_iff s hint owner ops r elapsed future quiet later stock _).mp first⟩

end HarnessSecurity.FederationRejection
