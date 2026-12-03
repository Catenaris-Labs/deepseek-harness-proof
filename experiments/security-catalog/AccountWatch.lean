import AccountIdentity
import GatewayApply
import «AccountWatchProgram.types»

namespace HarnessSecurity.AccountWatch
open Pure AccountIdentity AccountRoute

/-- The account package's descriptor projection: external endpoint, actual member,
    invocation mode and presence of a final host-provided cancellation signal. -/
def describes (ep : String) (d : GatewayApply.Definition) : Prop :=
  awMember ep ≠ "" ∧ d.service = "deepseekAccount" ∧
  d.implementation.getD d.methodName = awMember ep ∧ d.stream = awStream ep ∧ d.cancellation = awSignal ep ∧ d.params.length = (awArity ep).toNat

theorem member_range (ep : String) :
    awMember ep ∈ ["","getState","getProfile","getBalance","getNotifications","getNotificationContent",
      "reportNotificationEvent","startSignIn","cancelSignIn","signOut","hasRunningAccountTasks","watchExpiry","watchState"] := by
  unfold awMember
  repeat' first | decide | split

theorem host_only (ep : String) :
    awMember ep ≠ "getPlatformSession" ∧ awMember ep ≠ "getDeviceIdentity" ∧ awMember ep ≠ "resolveRequestCredential" := by
  have inRange := member_range ep
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> rw [h] at inRange <;> simp at inRange

theorem watch_dispatch (d : GatewayApply.Definition) (stock : describes "account/watch" d) :
    d.implementation.getD d.methodName = "watchState" ∧ d.stream = true ∧ d.cancellation = true := by
  exact ⟨stock.2.2.1,stock.2.2.2.1,stock.2.2.2.2.1⟩

theorem applied_member (reg : DescriptorRegistry.State GatewayApply.Definition) (src : String → Option GatewayApply.Definition)
    (t : HttpRouting.Tables) (x : HttpRouting.Access) (r : GatewayApply.Request) (h : GatewayApply.Host)
    (via : Bool) (p : GatewayApply.Prepared)
    (stock : ∀ d, DescriptorRegistry.resolve reg src r.endpoint = some d → describes r.endpoint d)
    (ran : GatewayApply.invocation reg src t x r h via = some p) :
    p.service = "deepseekAccount" ∧ p.member = awMember r.endpoint ∧
    p.member ≠ "getPlatformSession" ∧ p.member ≠ "getDeviceIdentity" ∧ p.member ≠ "resolveRequestCredential" := by
  obtain ⟨_,d,v,hd,_,prep,_,_⟩ := GatewayApply.body_authorized reg src t x r h via p ran
  obtain ⟨_,svc,member,_,_,_⟩ := GatewayApply.applied_arguments _ _ _ prep
  obtain ⟨_,service,impl,_,_⟩ := stock d hd
  have hm : p.member = awMember r.endpoint := member.trans impl
  exact ⟨svc.trans service,hm,by simpa only [hm] using host_only r.endpoint⟩

theorem watch_arguments (reg : DescriptorRegistry.State GatewayApply.Definition) (src : String → Option GatewayApply.Definition)
    (t : HttpRouting.Tables) (x : HttpRouting.Access) (r : GatewayApply.Request) (h : GatewayApply.Host)
    (via : Bool) (p : GatewayApply.Prepared) (endpoint : r.endpoint = "account/watch")
    (stock : ∀ d, DescriptorRegistry.resolve reg src r.endpoint = some d → describes r.endpoint d)
    (ran : GatewayApply.invocation reg src t x r h via = some p) :
    via = true ∧ p.member = "watchState" ∧ p.args = [.signal p.signal] := by
  obtain ⟨_,d,v,hd,_,prep,mode,_⟩ := GatewayApply.body_authorized reg src t x r h via p ran
  have spec := stock d hd
  rw [endpoint] at spec
  obtain ⟨member,stream,cancel⟩ := watch_dispatch _ spec
  have zero : d.params.length = 0 := spec.2.2.2.2.2
  obtain ⟨_,_,impl,len,_,pos⟩ := GatewayApply.applied_arguments _ _ _ prep
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,packet⟩ := (GatewayApply.prepare_iff ..).mp prep
  have kind : p.stream = d.stream := by rw [packet]; rfl
  have lengthOne : p.args.length = 1 := by simpa [GatewayApply.Definition.schema,zero,cancel] using len
  have first : p.args[0]? = some (.signal p.signal) := by
    simpa [GatewayApply.Definition.schema,zero] using pos cancel
  refine ⟨mode.trans (kind.trans stream),impl.trans member,?_⟩
  cases eq : p.args with
  | nil => simp [eq] at lengthOne
  | cons a rest =>
    simp [eq] at first lengthOne
    simp [first,lengthOne]

/-- Registration may mix packages. Only contributions claiming the requested
    endpoint need to agree with that endpoint's stock account descriptor. -/
abbrev Definition := GatewayApply.Definition
abbrev Reg := DescriptorRegistry.State Definition
abbrev Row := DescriptorRegistry.Descriptor Definition
abbrev Change := DescriptorRegistry.Action Definition

def tableOK (ep : String) (s : Reg) :=
  ∀ e, s.entries ep = some e → describes ep e.descriptor.value

def contributes (ep : String) : Change → Prop
  | .withdraw _ _ => True
  | .register _ ds => ∀ d ∈ ds, d.endpoint = ep → describes ep d.value

private theorem preserves_fold (ok : α → Prop) (f : α → β → α) (ds : List β) (s : α)
    (initial : ok s) (each : ∀ d ∈ ds, ∀ t, ok t → ok (f t d)) : ok (ds.foldl f s) := by
  induction ds generalizing s with
  | nil => exact initial
  | cons d ds ih =>
    exact ih (f s d) (each d (by simp) s initial) (fun x mem => each x (by simp [mem]))

private theorem registration_preserves (ep : String) (s : Reg) (e : Change)
    (before : tableOK ep s) (good : contributes ep e) : tableOK ep (DescriptorRegistry.step s e) := by
  cases e with
  | register owner ds =>
    simp only [DescriptorRegistry.step]
    split
    · apply preserves_fold _ _ _ _ before
      intro d mem t prev entry lookup
      by_cases name : ep = d.endpoint
      · simp [DescriptorRegistry.add,DescriptorRegistry.put,name] at lookup
        cases lookup
        exact good d mem name.symm
      · exact prev entry (by simpa [DescriptorRegistry.add,DescriptorRegistry.put,name] using lookup)
    · exact before
  | withdraw owner ds =>
    apply preserves_fold _ _ _ _ before
    intro d _ t prev e lookup
    cases active : t.entries d.endpoint with
    | none => exact prev _ (by simpa [DescriptorRegistry.remove,active] using lookup)
    | some x =>
      by_cases stale : x.owner ≠ owner
      · exact prev _ (by simpa [DescriptorRegistry.remove,active,stale] using lookup)
      · by_cases name : ep = d.endpoint
        · simp [DescriptorRegistry.remove,active,stale,DescriptorRegistry.put,name] at lookup
        · exact prev _ (by simpa [DescriptorRegistry.remove,active,stale,DescriptorRegistry.put,name] using lookup)

theorem resolution_history (ep : String) (events : List Change) (src : String → Option Definition)
    (contributions : ∀ e ∈ events, contributes ep e)
    (fallback : ∀ d, src ep = some d → describes ep d) :
    ∀ d, DescriptorRegistry.resolve (events.foldl DescriptorRegistry.step {}) src ep = some d → describes ep d := by
  have clean : tableOK ep ({} : Reg) := by simp [tableOK]
  have table := preserves_fold (tableOK ep) DescriptorRegistry.step events {} clean
    (fun e mem t prev => registration_preserves ep t e prev (contributions e mem))
  let s := events.foldl DescriptorRegistry.step ({} : Reg)
  intro d found
  change DescriptorRegistry.resolve s src ep = some d at found
  cases h : s.entries ep with
  | some entry =>
    rw [DescriptorRegistry.active_descriptor _ _ _ _ h] at found
    cases found
    exact table _ h
  | none =>
    cases seen : s.seen ep with
    | false => exact fallback _ (by simpa [DescriptorRegistry.first_lookup _ _ _ h seen] using found)
    | true => simp [DescriptorRegistry.withdrawn_descriptor _ _ _ h seen] at found

theorem account_watch_history (events : List Change) (src : String → Option Definition)
    (t : HttpRouting.Tables) (x : HttpRouting.Access) (r : GatewayApply.Request) (h : GatewayApply.Host)
    (via : Bool) (p : GatewayApply.Prepared) (ep : r.endpoint = "account/watch")
    (rows : ∀ e ∈ events, contributes r.endpoint e)
    (fallback : ∀ d, src r.endpoint = some d → describes r.endpoint d)
    (ran : GatewayApply.invocation (events.foldl DescriptorRegistry.step {}) src t x r h via = some p) :
    via = true ∧ p.member = "watchState" ∧ p.args = [.signal p.signal] :=
  watch_arguments _ _ _ _ _ _ _ _ ep (resolution_history _ _ _ rows fallback) ran

structure Attempt where
  id : String
  phase : String
  authorizeUrl : Option String := none
  /-- Canonical JS number spelling, with no rounding to integer milliseconds. -/
  expiresAt : Option String := none
  errorCode : Option String := none
  deriving DecidableEq, Repr

structure Progress where
  phase : String
  authorizeUrl : Option String := none
  expiresAt : Option String := none
  errorCode : Option String := none
  deriving DecidableEq, Repr

def advance (a : Attempt) (u : Progress) : Attempt :=
  ⟨a.id,u.phase,u.authorizeUrl,u.expiresAt.or a.expiresAt,u.errorCode.or a.errorCode⟩

def loginView (id : String) (changes : List Progress) :=
  changes.foldl advance (⟨id,"initializing",none,none,none⟩ : Attempt)

theorem stable_attempt_id (a : Attempt) (changes : List Progress) :
    (changes.foldl advance a).id = a.id := by
  induction changes generalizing a with
  | nil => rfl
  | cons c cs ih => exact ih (advance a c)

theorem latest_authorize_url (id : String) (changes : List Progress) (u : Progress) :
    (loginView id (changes ++ [u])).authorizeUrl = u.authorizeUrl := by
  simp [loginView,List.foldl_append,advance]

structure StateView where
  status : String
  attempt : Option Attempt
  usage : String
  topUp : String
  deriving DecidableEq, Repr

/-- External store rejection is tracked by source. Zod parsing and JS URL validation
    are shared with AccountIdentity.Fields. -/
def storage : Slot → String
  | .failed => "read-error"
  | .absent => awStatus true
  | .entry f => if awBadRecord true f.kind (schemaOK f) then "storage" else awStatus false

def fromStatus (s : String) (a : Option Attempt) : Except String StateView :=
  if s = "storage" || s = "read-error" then .error s else
    .ok ⟨s,if awHide (s == "signed-out") ((a.map Attempt.phase).getD "") then none else a,
      platform ++ awusageUrl,platform ++ awtopUpUrl⟩

def view (s : Slot) (a : Option Attempt) := fromStatus (storage s) a

theorem stored_presence (f : Fields) : storage (.entry f) = "credential-stored" ↔
    f.kind = "grant" ∧ schemaOK f = true := by simp [storage,awBadRecord,awStatus]

theorem presence_with_foreign_issuer (f : Fields) (org : String) (kind : f.kind = "grant")
    (valid : schemaOK f = true) (parsed : f.issuer = some org) (foreign_ : org ≠ platform) :
    storage (.entry f) = "credential-stored" ∧
      reader ⟨false,false,false⟩ (.entry f) = "protocol" := by
  exact ⟨(stored_presence f).mpr ⟨kind,valid⟩,by simp [reader,aiRead,kind,valid,parsed,foreign_]⟩

theorem view_substitution (f : Fields) (l r : String) (valid : l.isEmpty = r.isEmpty) :
    storage (.entry {f with token := some l}) = storage (.entry {f with token := some r}) := by
  simp [storage,schemaOK,valid,awBadRecord]

theorem signed_out_hides_success (a : Attempt) (done_ : a.phase = "succeeded") :
    view .absent (some a) = .ok ⟨"signed-out",none,platform ++ "/usage",platform ++ "/top_up"⟩ := by
  simp [view,storage,fromStatus,awStatus,awHide,done_,awusageUrl,awtopUpUrl]

inductive Notice | snapshot | credential | identity
  deriving DecidableEq
def Notice.tag : Notice → String
  | .snapshot => "snapshot" | .credential => "credentials-changed" | .identity => "identity"

def pending (initial : String) (notices : List Notice) :=
  notices.foldl (fun p k => awPending k.tag awIdentity p) initial

theorem remote_identity_quiet (p : String) (xs : List Notice) :
    pending p (.identity :: xs) = pending p xs := rfl

theorem credentials_keep_priority (xs : List Notice) :
    pending "credentials-changed" xs = "credentials-changed" := by
  induction xs with
  | nil => rfl
  | cons k tail ih => cases k <;> exact ih

structure Round where
  before : List Notice := []
  during : List Notice := []
  closed : Bool := false
  aborted : Bool := false
  changed : Bool := false
  closedAfter : Bool := false
  abortedAfter : Bool := false
  attempt : Option Attempt := none

structure Trace where
  updates : List (String × StateView) := []
  reads : Nat := 0
  error : Option String := none
  deriving DecidableEq, Repr

/-- One round samples the loop guard. With a pending event it consumes the
    event, awaits getState, coalesces new notifications, then checks liveness.
    The store is indexed by completed/failed reads, never by notification count. -/
def trace (status : Nat → String) : List Round → String → Nat → Trace
  | [],_,_ => {}
  | r::rs,p,n =>
    if !awOpen r.closed r.aborted then {} else
    let tag := pending p r.before
    if tag.isEmpty then trace status rs tag n else
    match fromStatus (status n) r.attempt with
    | .error e => ⟨[],1,some e⟩
    | .ok v =>
      let tail := if r.closedAfter || r.abortedAfter then {} else trace status rs (pending "" r.during) (n+1)
      ⟨(if awDiscard r.changed r.abortedAfter r.closedAfter then [] else [(tag,v)]) ++ tail.updates,tail.reads+1,tail.error⟩

def watch (reads : Nat → Slot) (rs : List Round) := trace (storage ∘ reads) rs awInitial 0

theorem whole_watch_substitution (reads reads' : Nat → Slot) (rs : List Round)
    (same : ∀ n, storage (reads n) = storage (reads' n)) : watch reads rs = watch reads' rs := by
  have eq : storage ∘ reads = storage ∘ reads' := funext same
  simp [watch,eq]

theorem watch_token_substitution (fs : Nat → Fields) (left right : Nat → String) (rs : List Round)
    (valid : ∀ n, (left n).isEmpty = (right n).isEmpty) :
    watch (fun n => .entry {fs n with token := some (left n)}) rs =
    watch (fun n => .entry {fs n with token := some (right n)}) rs :=
  whole_watch_substitution _ _ _ (fun n => view_substitution _ _ _ (valid n))

theorem changed_lifetime_drops (s : Nat → String) (r : Round) (rs : List Round) (p : String) (n : Nat)
    (open_ : awOpen r.closed r.aborted = true) (tag : (pending p r.before).isEmpty = false)
    (changed : r.changed = true) (live : r.closedAfter = false ∧ r.abortedAfter = false)
    (v : StateView) (ok : fromStatus (s n) r.attempt = .ok v) :
    (trace s (r::rs) p n).updates = (trace s rs (pending "" r.during) (n+1)).updates := by
  simp [trace,open_,tag,ok,changed,live.1,live.2,awDiscard]

def visibleNotices (notices : List Notice) := notices.filter (· != .identity)

theorem pending_visible (p : String) (xs : List Notice) :
    pending p (visibleNotices xs) = pending p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | identity => exact ih p
    | snapshot => exact ih (awPending "snapshot" awIdentity p)
    | credential => exact ih (awPending "credentials-changed" awIdentity p)

def publicRound (r : Round) := {r with before := visibleNotices r.before, during := visibleNotices r.during}

theorem identity_notices_private (s : Nat → String) (rounds : List Round) (p : String) (n : Nat) :
    trace s (rounds.map publicRound) p n = trace s rounds p n := by
  induction rounds generalizing p n with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,trace,publicRound,pending_visible,ih]

theorem read_evidence (status : Nat → String) (rounds : List Round) (p : String) (n : Nat)
    (item : String × StateView) (seen : item ∈ (trace status rounds p n).updates) :
    ∃ r ∈ rounds, ∃ i ≥ n, awOpen r.closed r.aborted = true ∧
      awDiscard r.changed r.abortedAfter r.closedAfter = false ∧
      fromStatus (status i) r.attempt = .ok item.2 := by
  induction rounds generalizing p n with
  | nil => simp [trace] at seen
  | cons r rs ih =>
    by_cases opened : awOpen r.closed r.aborted = true
    · by_cases idle : (pending p r.before).isEmpty = true
      · obtain ⟨a,mem,i,ge,h⟩ := ih _ _ (by simpa [trace,opened,idle] using seen)
        exact ⟨a,List.mem_cons_of_mem _ mem,i,ge,h⟩
      · cases result : fromStatus (status n) r.attempt with
        | error e => simp [trace,opened,idle,result] at seen
        | ok value =>
          by_cases hide : awDiscard r.changed r.abortedAfter r.closedAfter = true
          · by_cases stopped : (r.closedAfter || r.abortedAfter) = true
            · simp [trace,opened,idle,result,hide,stopped] at seen
            · obtain ⟨a,mem,i,ge,h⟩ := ih _ (n+1) (by simpa [trace,opened,idle,result,hide,stopped] using seen)
              exact ⟨a,List.mem_cons_of_mem _ mem,i,by omega,h⟩
          · have live : (r.closedAfter || r.abortedAfter) = false := by
              cases h₁ : r.closedAfter <;> cases h₂ : r.abortedAfter <;> simp_all [awDiscard]
            simp [trace,opened,idle,result,hide,live] at seen
            rcases seen with first | rest
            · subst item
              exact ⟨r,by simp,n,by omega,opened,by simpa using hide,result⟩
            · obtain ⟨a,mem,i,ge,h⟩ := ih _ (n+1) rest
              exact ⟨a,List.mem_cons_of_mem _ mem,i,by omega,h⟩
    · simp [trace,opened] at seen

end HarnessSecurity.AccountWatch
