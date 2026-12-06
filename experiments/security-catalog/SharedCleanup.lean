import NestedCallbacks
import «SharedCleanupProgram.def»

namespace HarnessSecurity.NestedCleanup.Shared

/-- Cordis publishes inFlight only after callback() returns a promise.
    Cleared promises still settle the continuations that already joined. -/
inductive Flight | absent | busy | settled (ok : Bool)
  deriving Repr, DecidableEq, BEq

structure Lane where
  todo : List Callback
  phase : Phase := .running
  joined : Option Nat := none
  deriving Repr, DecidableEq

structure World where
  lane : Nat → Lane
  claimed : List Nat
  log : List (Nat × Nat)
  flight : Nat → Flight

def put (f : Nat → α) (key : Nat) (value : α) (i : Nat) :=
  if i = key then value else f i

def initial (root : Nat → Nat) : World :=
  ⟨fun i => ⟨[.direct (root i)],.running,none⟩, [], [], fun _ => .absent⟩

def localState (s : World) (i : Nat) : CallState :=
  ⟨(s.lane i).todo,s.claimed,[],(s.lane i).phase⟩

/-- A fresh callback reports its host result. A spent direct callback joins
    only a still-published task. A spent awaited alias returns synchronously. -/
def delivery (s : World) (i : Nat) (host : Reply) : Reply × Option Nat :=
  let lane := s.lane i
  match lane.phase, lane.joined, lane.todo with
  | .waiting, some id, _ =>
    match s.flight id with
    | .settled ok => (if ok then .ok else .fail, none)
    | _ => (.wait,some id)
  | .running, _, .direct id :: _ =>
    if id ∈ s.claimed then
      if Pure.sharedTask (decide (s.flight id = .busy)) false then (.wait,some id) else (.ok,none)
    else (host,none)
  | _, _, _ => (host,none)

inductive Event
  | run (lane : Nat) (host : Reply)
  | publish (id : Nat)
  | settleTask (id : Nat) (ok : Bool)
  deriving Repr, DecidableEq

def step (c : Catalog) (es : List Registration) (s : World) : Event → World
  | .run i reply =>
    let (r,joined) := delivery s i reply
    let out := dispatch c es (localState s i) r
    { s with lane := put s.lane i ⟨out.pending,out.phase,joined⟩, claimed := out.claimed,
             log := (out.released.map (i,·)) ++ s.log }
  | .publish id =>
    if id ∈ s.claimed ∧ s.flight id = .absent then {s with flight := put s.flight id .busy} else s
  | .settleTask id ok =>
    if s.flight id = .busy then {s with flight := put s.flight id (.settled ok)} else s

def execute (c : Catalog) (es : List Registration) (root : Nat → Nat) (events : List Event) :=
  events.foldl (step c es) (initial root)

structure Safe (c : Catalog) (es : List Registration) (root : Nat → Nat) (s : World) : Prop where
  queued : ∀ i cb, cb ∈ (s.lane i).todo → Reach c (es.map graphEvent) (root i) cb.target
  source : ∀ i id, (i,id) ∈ s.log → Reach c (es.map graphEvent) (root i) (.wrapper id) ∧
    (c.token id).isSome = true ∧ id ∈ s.claimed
  once : (s.log.map Prod.snd).Nodup

private theorem tick_claims (c : Catalog) (es : List Setup) (s : Run) (r : Reply) (empty : s.released = []) :
    (∀ x ∈ s.claimed, x ∈ (tick c es s r).claimed) ∧
    (∀ x ∈ (tick c es s r).released, x ∉ s.claimed) := by
  cases s with | mk todo claimed released phase =>
    change released = [] at empty
    subst released
    cases phase <;> cases todo with
    | nil => cases r <;> simp [tick,settle]
    | cons cb tail =>
      cases cb with
      | host => cases r <;> simp [tick,settle]
      | wrapper id =>
        by_cases seen : id ∈ claimed <;> cases kind : c.token id <;> cases r <;>
          simp_all [tick,settle]

private theorem safe_run (c : Catalog) (es : List Registration) (root : Nat → Nat)
    (s : World) (h : Safe c es root s) (i : Nat) (reply : Reply) :
    Safe c es root (step c es s (.run i reply)) := by
  let localRun := localState s i
  let r := (delivery s i reply).1
  let out := dispatch c es localRun r
  have start : Valid c (es.map graphEvent) (root i) (erase localRun) := by
    refine ⟨?_,by simp [localRun,localState,erase],by simp [localRun,localState,erase]⟩
    intro x hx
    obtain ⟨cb,mem,rfl⟩ := List.mem_map.mp hx
    exact h.queued i cb mem
  have eq := dispatch_refines c es localRun r
  have valid : Valid c (es.map graphEvent) (root i) (erase out) := by
    rw [show erase out = _ from eq]; exact valid_tick start _
  obtain ⟨more,fresh⟩ := tick_claims c (es.map graphEvent) (erase localRun) (effective localRun r) rfl
  rw [←eq] at more fresh
  change (∀ x ∈ s.claimed, x ∈ out.claimed) at more
  change (∀ x ∈ out.released, x ∉ s.claimed) at fresh
  constructor
  · intro j cb member
    by_cases same : j = i
    · subst j
      apply valid.pending cb.target
      exact List.mem_map.mpr ⟨cb,by simpa [step,put,out,localRun,r] using member,rfl⟩
    · apply h.queued j cb
      simpa [step,put,same] using member
  · intro j id member
    change (j,id) ∈ out.released.map (i,·) ++ s.log at member
    rcases List.mem_append.mp member with now | prior
    · obtain ⟨x,mem,tag⟩ := List.mem_map.mp now
      cases tag
      obtain ⟨path,claim,kind⟩ := valid.released _ mem
      exact ⟨path,kind,claim⟩
    · obtain ⟨path,kind,claimed⟩ := h.source j id prior
      exact ⟨path,kind,more _ claimed⟩
  · change ((out.released.map (i,·) ++ s.log).map Prod.snd).Nodup
    have ids : (out.released.map (i,·)).map Prod.snd = out.released := by
      rw [List.map_map]
      change out.released.map id = out.released
      simp
    rw [List.map_append,ids]
    apply List.pairwise_append.mpr
    refine ⟨valid.once,h.once,?_⟩
    intro x hx y hy eqxy
    subst y
    obtain ⟨⟨j,id⟩,logged,rfl⟩ := List.mem_map.mp hy
    exact fresh id hx (h.source j id logged).2.2

/-- Every release in any interleaving has a path from the lane that performed
    it, and a wrapper can release at most once across all lanes together. -/
theorem schedule_safe (c : Catalog) (es : List Registration) (root : Nat → Nat) (events : List Event) :
    Safe c es root (execute c es root events) := by
  have fold (s : World) (h : Safe c es root s) : Safe c es root (events.foldl (step c es) s) := by
    induction events generalizing s with
    | nil => exact h
    | cons e rest ih =>
      apply ih
      cases e with
      | run i reply => exact safe_run c es root s h i reply
      | publish id => simp only [step]; split <;> exact ⟨h.queued,h.source,h.once⟩
      | settleTask id ok => simp only [step]; split <;> exact ⟨h.queued,h.source,h.once⟩
  apply fold
  refine ⟨?_,by simp [initial],by simp [initial]⟩
  intro i cb present
  simp [initial] at present
  subst cb; exact Reach.start

theorem joined_waits (s : World) (i id : Nat) (r : Reply) (waiting : (s.lane i).phase = .waiting)
    (joined : (s.lane i).joined = some id) (busy : s.flight id = .busy) :
    delivery s i r = (.wait,some id) := by simp [delivery,waiting,joined,busy]

theorem joined_observes_settlement (s : World) (i id : Nat) (r : Reply) (ok : Bool)
    (waiting : (s.lane i).phase = .waiting) (joined : (s.lane i).joined = some id)
    (done : s.flight id = .settled ok) :
    delivery s i r = (if ok then .ok else .fail,none) := by simp [delivery,waiting,joined,done]

theorem projected_task (published returned : Bool) :
    sharedTask published returned = some (published || returned) := by cases published <;> rfl

theorem spent_wrapper_joins_iff (s : World) (i id : Nat) (rest : List Callback) (r : Reply)
    (running : (s.lane i).phase = .running) (head : (s.lane i).todo = .direct id :: rest)
    (spent : id ∈ s.claimed) :
    (delivery s i r).2 = some id ↔ s.flight id = .busy := by
  cases task : s.flight id <;> simp [delivery,running,head,spent,task,Pure.sharedTask]

theorem joined_cannot_release (c : Catalog) (es : List Registration) (s : World) (i id : Nat)
    (r : Reply) (waiting : (s.lane i).phase = .waiting) (joined : (s.lane i).joined = some id)
    (busy : s.flight id = .busy) :
    let out := step c es s (.run i r)
    out.log = s.log ∧ out.claimed = s.claimed ∧ out.lane i = s.lane i := by
  have waits := joined_waits s i id r waiting joined busy
  have record : (⟨(s.lane i).todo,.waiting,some id⟩ : Lane) = s.lane i := by rw [←waiting,←joined]
  simpa [step,waits,dispatch,localState,waiting,settle,put] using record

end HarnessSecurity.NestedCleanup.Shared
