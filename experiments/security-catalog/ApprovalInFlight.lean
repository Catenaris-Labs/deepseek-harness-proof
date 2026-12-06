import ApprovalSources

namespace HarnessSecurity.ApprovalInFlight
open ApprovalSources ApprovalProfile WebApproval Pure

/-- One already-resolved public waterfall. Each bound callback denotes the
    mount captured for this request. The registry can change independently. -/
inductive Phase
  | ready
  | pending (bound : Nat)
  | result (bound : Nat) (value : String)
  | terminal
  | failed
  deriving DecidableEq, Repr

structure Flight where
  live : Registry
  remaining : List Nat
  closed : List Nat
  phase : Phase

inductive Input
  | edit (op : Action)
  | close (bound : Nat)
  | enter
  | reply (bound : Nat) (a : Attempt)

def start (ops : List Action) (filter : Bool) (accepts : Nat → Bool) : Flight :=
  let s := registry ApprovalSources.empty ops
  ⟨s,snapshot s filter accepts,[],.ready⟩

def enterPhase (scope : Scope) (closed : Bool) (id : Nat) : Phase :=
  let route := webForwardRoute scope.carrier.isSome scope.agent.isSome (scope.carrier == scope.agent)
    (flightAccepts closed)
  if route = "next" then .ready else if route = "failed" then .failed else .pending id

def settle (id : Nat) : Option Replies.Answer → Phase
  | none => .pending id
  | some .next => .ready
  | some .rejected => .failed
  | some (.result value) => .result id value

def advance (scope : Nat → Scope) (key : Nat → String) (s : Flight) : Input → Flight
  | .edit op => {s with live := replay s.live (changes op)}
  | .close id =>
    {s with closed := id :: s.closed, phase := if s.phase = .pending id then .failed else s.phase}
  | .enter =>
    if s.phase ≠ .ready then s else
      match s.remaining with
      | [] => {s with phase := .terminal}
      | id :: tail => {s with remaining := tail, phase := enterPhase (scope id) (decide (id ∈ s.closed)) id}
  | .reply id a =>
    if s.phase = .pending id then
      {s with phase := settle id (DshLiveApproval.advance (key id) a.live (.reply a.submit)).2}
    else s

def run (scope : Nat → Scope) (key : Nat → String) (s : Flight) (events : List Input) :=
  events.foldl (advance scope key) s

def completion : Phase → WebApproval.Completion
  | .ready | .pending _ => .waiting
  | .result _ value => .value value
  | .terminal => .value webDefaultAnswer
  | .failed => .failed

private theorem enter_cases (s : Scope) (closed : Bool) (id : Nat) :
    enterPhase s closed id = .ready ∨ enterPhase s closed id = .failed ∨ enterPhase s closed id = .pending id := by
  simp only [enterPhase]; split
  · simp
  · split <;> simp

theorem closed_cannot_enqueue (s : Scope) (id : Nat) : enterPhase s true id ≠ .pending id := by
  obtain ⟨carrier,agent,pushed⟩ := s
  cases carrier <;> cases agent <;> simp [enterPhase,webForwardRoute,flightAccepts]
  grind

/-- The reference to a pending or returning callback must still come from
    the captured list, even after a different version has taken its place. -/
def fromRoster (roster : List Nat) (s : Flight) : Prop :=
  (∀ i ∈ s.remaining, i ∈ roster) ∧
  match s.phase with
  | .pending id | .result id _ => id ∈ roster
  | _ => True

private theorem advance_roster (scope : Nat → Scope) (key : Nat → String) (roster : List Nat)
    (s : Flight) (e : Input) (ok : fromRoster roster s) : fromRoster roster (advance scope key s e) := by
  obtain ⟨remaining,origin⟩ := ok
  cases e with
  | edit => exact ⟨remaining,origin⟩
  | close id =>
    refine ⟨remaining,?_⟩
    by_cases same : s.phase = .pending id
    · simp [advance,same]
    · simpa only [advance,ite_eq_right same] using origin
  | reply id a =>
    refine ⟨?_,?_⟩
    · by_cases same : s.phase = .pending id <;> simpa only [advance,ite_true,ite_false,same] using remaining
    · by_cases same : s.phase = .pending id
      · have mem : id ∈ roster := by simpa [same] using origin
        cases h : (DshLiveApproval.advance (key id) a.live (.reply a.submit)).2 with
        | none => simpa [advance,same,h,settle] using mem
        | some v => cases v <;> simp [advance,same,h,settle,mem]
      · simpa only [advance,ite_eq_right same] using origin
  | enter =>
    by_cases ready : s.phase = .ready
    · cases tail : s.remaining with
      | nil => simp [advance,ready,tail,fromRoster]
      | cons id rest =>
        have mem := remaining id (by simp [tail])
        have sub : ∀ i ∈ rest, i ∈ roster := fun i m => remaining i (by simp [tail,m])
        rcases enter_cases (scope id) (decide (id ∈ s.closed)) id with h | h | h <;>
          simp only [advance,ready,ne_self_iff_false,ite_false,tail,fromRoster,h] <;> exact ⟨sub,by trivial⟩
    · exact (by simpa [advance,ready,fromRoster] using And.intro remaining origin)

theorem run_roster (scope : Nat → Scope) (key : Nat → String) (ops : List Action) (filter : Bool)
    (accepts : Nat → Bool) (events : List Input) :
    let initial := start ops filter accepts
    fromRoster initial.remaining (run scope key initial events) := by
  let initial := start ops filter accepts
  have keep (s : Flight) (xs : List Input) (ok : fromRoster initial.remaining s) :
      fromRoster initial.remaining (run scope key s xs) := by
    induction xs generalizing s with
    | nil => exact ok
    | cons e es ih => exact ih _ (advance_roster _ _ _ _ _ ok)
  exact keep initial events ⟨by simp, trivial⟩

/-- Fresh proxy ordinals start above every binding already present. A new
    mount after capture can only answer a later request. -/
theorem later_binding_cannot_answer (scope : Nat → Scope) (key : Nat → String) (ops : List Action)
    (filter : Bool) (accepts : Nat → Bool) (events : List Input) (id : Nat) (v : String)
    (fresh : (registry ApprovalSources.empty ops).fresh ≤ id) :
    (run scope key (start ops filter accepts) events).phase ≠ .result id v := by
  intro done
  have origin := (run_roster scope key ops filter accepts events).2
  rw [done] at origin
  change id ∈ snapshot (registry ApprovalSources.empty ops) filter accepts at origin
  obtain ⟨h,eligible,rfl⟩ := List.mem_map.mp origin
  have validRegistry : valid (registry ApprovalSources.empty ops) :=
    replay_valid _ _ (by simp [valid,ApprovalSources.empty])
  exact (Nat.not_lt_of_ge fresh) (validRegistry.2 h (List.mem_filter.mp eligible).1)

private theorem pending_route (s : Scope) (closed : Bool) (id target : Nat)
    (hit : enterPhase s closed id = .pending target) :
    target = id ∧ closed = false ∧ ∃ agent, s.carrier = some agent ∧ s.agent = some agent := by
  obtain ⟨carrier,agent,pushed⟩ := s
  cases closed <;> cases carrier <;> cases agent <;> simp_all [enterPhase,webForwardRoute,flightAccepts] <;> grind

/-- A pending request was accepted by a live queue for the very same Agent.
    Once its own source closes, subsequent table edits and replies do not
    make that captured registration pending again. -/
def livePending (scope : Nat → Scope) (s : Flight) : Prop :=
  ∀ id, s.phase = .pending id → id ∉ s.closed ∧
    ∃ agent, (scope id).carrier = some agent ∧ (scope id).agent = some agent

private theorem advance_live (scope : Nat → Scope) (key : Nat → String) (s : Flight)
    (e : Input) (ok : livePending scope s) : livePending scope (advance scope key s e) := by
  intro id hit
  cases e with
  | edit => exact ok id hit
  | close i =>
    by_cases same : s.phase = .pending i
    · simp [advance,same] at hit
    · simp only [advance,ite_eq_right same] at hit
      have other : id ≠ i := fun eq => same (eq ▸ hit)
      obtain ⟨openQueue,agent⟩ := ok id hit
      exact ⟨by simpa [advance,other] using openQueue,agent⟩
  | enter =>
    by_cases ready : s.phase = .ready
    · cases rem : s.remaining with
      | nil => simp [advance,ready,rem] at hit
      | cons i tail =>
        simp only [advance,ready,ne_self_iff_false,ite_false,rem] at hit ⊢
        obtain ⟨rfl,opened,agent⟩ := pending_route _ _ _ _ hit
        exact ⟨by simpa using opened,agent⟩
    · simpa [advance,ready] using ok id (by simpa [advance,ready] using hit)
  | reply i a =>
    by_cases pending : s.phase = .pending i
    · have bound : i = id := by
        cases h : (DshLiveApproval.advance (key i) a.live (.reply a.submit)).2 with
        | none => simpa [advance,pending,h,settle] using hit
        | some ans => cases ans <;> simp [advance,pending,h,settle] at hit
      subst i
      simpa [advance,pending] using ok id pending
    · simpa [advance,pending] using ok id (by simpa [advance,pending] using hit)

private theorem run_live (scope : Nat → Scope) (key : Nat → String) (s : Flight) (xs : List Input)
    (ok : livePending scope s) : livePending scope (run scope key s xs) := by
  induction xs generalizing s with
  | nil => exact ok
  | cons e es ih => exact ih _ (advance_live _ _ _ _ ok)

theorem pending_at_reply (scope : Nat → Scope) (key : Nat → String) (ops : List Action)
    (filter : Bool) (accepts : Nat → Bool) (events : List Input) :
    livePending scope (run scope key (start ops filter accepts) events) :=
  run_live _ _ _ _ (by intro id h; simp [start] at h)

private theorem closed_persists (scope : Nat → Scope) (key : Nat → String) (s : Flight)
    (xs : List Input) (id : Nat) (closed : id ∈ s.closed) : id ∈ (run scope key s xs).closed := by
  induction xs generalizing s with
  | nil => exact closed
  | cons e es ih =>
    apply ih
    cases e with
    | edit => exact closed
    | close => exact List.mem_cons_of_mem _ closed
    | reply i a => by_cases h : s.phase = .pending i <;> simpa [advance,h] using closed
    | enter => by_cases h : s.phase = .ready <;> cases rem : s.remaining <;> simpa [advance,h,rem] using closed

private theorem reply_grant (key : String) (a : Attempt) :
    (DshLiveApproval.advance key a.live (.reply a.submit)).2 = some (.result "allowed-once") ↔
      ownerGrant {a with key} := by
  rw [DshLiveApproval.allowed_reply_iff]
  simp [ownerGrant]

/-- Locate the particular reply that first changed this request to allowed.
    A late reply to a cancelled request cannot make that transition. -/
private theorem grant_step (scope : Nat → Scope) (key : Nat → String) (s : Flight) (e : Input) (id : Nat)
    (old : s.phase ≠ .result id "allowed-once")
    (hit : (advance scope key s e).phase = .result id "allowed-once") :
    ∃ a, e = .reply id a ∧ s.phase = .pending id ∧ ownerGrant {a with key := key id} := by
  cases e with
  | edit => exact False.elim (old hit)
  | close i => simp [advance] at hit; split at hit <;> simp_all
  | enter =>
    by_cases ready : s.phase = .ready
    · cases h : s.remaining with
      | nil => simp [advance,ready,h] at hit
      | cons i rest =>
        rcases enter_cases (scope i) (decide (i ∈ s.closed)) i with eq | eq | eq <;> simp only [advance,ready,ne_self_iff_false,ite_false,h,eq] at hit <;> contradiction
    · simp_all [advance]
  | reply i a =>
    by_cases pending : s.phase = .pending i
    · cases h : (DshLiveApproval.advance (key i) a.live (.reply a.submit)).2 with
      | none => simp [advance,pending,h,settle] at hit
      | some ans =>
        cases ans <;> simp_all [advance,settle]
        obtain ⟨rfl,rfl⟩ := hit
        exact (reply_grant _ _).mp h
    · simp_all [advance]

theorem grant_history (scope : Nat → Scope) (key : Nat → String) (s : Flight) (events : List Input) (id : Nat)
    (old : s.phase ≠ .result id "allowed-once") (hit : (run scope key s events).phase = .result id "allowed-once") :
    ∃ pre a post, events = pre ++ .reply id a :: post ∧ (run scope key s pre).phase = .pending id ∧
      ownerGrant {a with key := key id} := by
  induction events generalizing s with
  | nil => exact False.elim (old hit)
  | cons e es ih =>
    by_cases first : (advance scope key s e).phase = .result id "allowed-once"
    · obtain ⟨a,rfl,pending,owner⟩ := grant_step _ _ _ _ _ old first
      exact ⟨[],a,es,rfl,pending,owner⟩
    · obtain ⟨pre,a,post,eq,pending,owner⟩ := ih _ first hit
      exact ⟨e :: pre,a,post,by simp [eq],pending,owner⟩

/-- Closing a source can coexist with an earlier grant. A source which has
    closed before granting cannot supply a new grant under any future edits. -/
theorem closed_before_grant (scope : Nat → Scope) (key : Nat → String) (s : Flight) (xs : List Input)
    (id : Nat) (ok : livePending scope s) (ended : id ∈ s.closed) (old : s.phase ≠ .result id "allowed-once") :
    (run scope key s xs).phase ≠ .result id "allowed-once" := by
  intro hit
  obtain ⟨pre,_,_,_,pending,_⟩ := grant_history _ _ _ _ _ old hit
  exact (run_live scope key s pre ok id pending).1 (closed_persists _ _ _ _ _ ended)

theorem settled_value_persists (scope : Nat → Scope) (key : Nat → String) (s : Flight) (xs : List Input)
    (id : Nat) (value : String) (done : s.phase = .result id value) :
    (run scope key s xs).phase = .result id value := by
  induction xs generalizing s with
  | nil => exact done
  | cons e es ih =>
    apply ih
    cases e <;> simp [advance,done]

def prepare (s : Flight) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) :=
  let events := ticks.filterMap (event (completion s.phase))
  let rows := ApprovalRace.publish log middle q ta td c.turn c.asked c.decided
    (ApprovalRace.decide true c.early c.policy events)
  (rows.1,ApprovalRace.dispatch c.service c.agent rows.2 c.guardDenied c.caller c.late)

theorem dispatch_iff (s : Flight) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) :
    (prepare s ticks c log middle q ta td).2 = true ↔
    (∃ id, s.phase = .result id "allowed-once") ∧ c.service = true ∧ c.agent = true ∧
    c.turn = true ∧ c.asked = true ∧ c.decided = true ∧ c.guardDenied = false ∧
    c.late = false ∧ c.early = false ∧ c.policy ≠ "never" ∧ timelyGrant ticks := by
  let evs := ticks.filterMap (event (completion s.phase))
  have gate := ApprovalRace.asked_dispatch_iff log middle q ta td c.turn c.asked c.decided c.service c.agent
    c.early c.guardDenied c.caller c.late c.policy evs
  constructor
  · intro hit
    obtain ⟨pre,mid,post,order,_,_⟩ := ApprovalRace.dispatched_answer_origin log middle q ta td c.turn c.asked
      c.decided c.service c.agent c.early c.guardDenied c.caller c.late c.policy evs hit
    have seen : ApprovalRace.Event.answer "allowed-once" ∈ evs := by simp [order]
    obtain ⟨tick,_,obs⟩ := List.mem_filterMap.mp seen
    have raw : completion s.phase = .value "allowed-once" := by
      cases tick <;> cases eq : completion s.phase <;> simp_all [event]
    refine ⟨?_,by simpa only [evs,raw,timelyGrant] using gate.mp hit⟩
    cases h : s.phase <;> simp_all [completion,webDefaultAnswer]
  · rintro ⟨⟨id,h⟩,checks⟩
    exact gate.mpr (by simpa only [evs,h,completion,timelyGrant] using checks)

theorem dispatch_authority (scope : Nat → Scope) (key : Nat → String) (ops : List Action) (filter : Bool)
    (accepts : Nat → Bool) (events : List Input) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json)
    (hit : (prepare (run scope key (start ops filter accepts) events) ticks c log middle q ta td).2 = true) :
    ∃ id before ctx count after pre a post,
      ops = before ++ .mount ctx count :: after ∧ 2 ≤ count ∧ id = (registry ApprovalSources.empty before).fresh ∧
      (filter = false ∨ accepts ctx = true) ∧ .dispose id ∉ after ∧
      events = pre ++ .reply id a :: post ∧ (run scope key (start ops filter accepts) pre).phase = .pending id ∧
      id ∉ (run scope key (start ops filter accepts) pre).closed ∧
      (∃ agent, (scope id).carrier = some agent ∧ (scope id).agent = some agent) ∧
      ownerGrant {a with key := key id} ∧
      (prepare (run scope key (start ops filter accepts) events) ticks c log middle q ta td).1 =
        log ++ [ApprovalLog.askedRow q log.length ta] ++ middle ++
        [ApprovalLog.decidedRow q.id "allowed-once" (log.length+1+middle.length) td] := by
  obtain ⟨⟨id,won⟩,_⟩ := (dispatch_iff ..).mp hit
  have origins := (run_roster scope key ops filter accepts events).2
  rw [won] at origins
  obtain ⟨before,ctx,count,after,cut,n,origin,ok,notRemoved⟩ := selected_origin ops filter accepts id origins
  obtain ⟨pre,a,post,reply,pending,owner⟩ := grant_history scope key _ events id (by simp [start]) won
  obtain ⟨opened,agent⟩ := pending_at_reply scope key ops filter accepts pre id pending
  exact ⟨id,before,ctx,count,after,pre,a,post,cut,n,origin,ok,notRemoved,reply,pending,opened,agent,owner,
    ApprovalRace.dispatched_audit_pair log middle q ta td c.turn c.asked c.decided c.service c.agent c.early
      true c.guardDenied c.caller c.late c.policy _ hit⟩

end HarnessSecurity.ApprovalInFlight
