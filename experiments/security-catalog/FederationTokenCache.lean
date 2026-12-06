import FederationClient

namespace HarnessSecurity.FederationTokenCache
open FederationClient

structure State where
  cached : Option String := none
  forced : Bool := false
  next : Nat := 0
  pending : Option Nat := none
  live : List Nat := []
  deriving Repr, DecidableEq

inductive Answer | ready (value : String) | waitFor (ticket : Nat) deriving Repr, DecidableEq
structure Read where
  nextState : State
  answer : Answer
  started : Option (Nat × Bool)
  deriving Repr

private def beginCall (s : State) : State :=
  {s with pending := some s.next, live := s.next :: s.live, next := s.next+1}

private def refresh (s : State) (force : Bool) : Read :=
  if Pure.fcJoin s.pending.isSome force then ⟨s,.waitFor (s.pending.getD 0),none⟩
  else ⟨beginCall s,.waitFor s.next,some (s.next,force)⟩

/-- remaining is none for a cached token without expiry. For a finite
    binary64 subtraction it is the ceiling of expiresAt minus the sampled
    clock, which preserves strict comparison with both integer thresholds.
    elapsed is the separately sampled clock less the last advisory error time. -/
def get (s : State) (remaining : Option Int) (elapsed : Int) : Read := Id.run do
  let before := {s with forced := false}
  if Pure.fcRequired s.forced s.cached.isNone then return refresh before s.forced
  let value := s.cached.getD ""
  let some seconds := remaining | return ⟨before,.ready value,none⟩
  if Pure.fcFresh seconds then return ⟨before,.ready value,none⟩
  if Pure.fcServeOld seconds then
    if s.pending.isSome || Pure.fcBackoff elapsed then return ⟨before,.ready value,none⟩
    return ⟨beginCall before,.ready value,some (s.next,false)⟩
  return refresh before false

theorem ready_iff (s : State) (remaining : Option Int) (elapsed : Int) (value : String) :
    (get s remaining elapsed).answer = .ready value ↔ s.forced = false ∧ s.cached = some value ∧
      (remaining = none ∨ ∃ t, remaining = some t ∧ 30 < t) := by
  cases s with
  | mk cached force n pending live =>
    cases cached <;> cases force <;> cases remaining <;>
      simp [get,refresh,Pure.fcRequired,Pure.fcFresh,Pure.fcServeOld] <;> split_ifs <;> simp_all
    omega

theorem advisory_start_iff (s : State) (remaining : Option Int) (elapsed : Int) (v : String) :
    ((get s remaining elapsed).answer = .ready v ∧ (get s remaining elapsed).started.isSome = true) ↔
      s.forced = false ∧ s.cached = some v ∧ (∃ t, remaining = some t ∧ 30 < t ∧ t ≤ 120) ∧
      s.pending = none ∧ 5 ≤ elapsed := by
  cases s with
  | mk cached force n pending live =>
    cases cached <;> cases force <;> cases remaining <;> cases pending <;>
      simp [get,refresh,Pure.fcRequired,Pure.fcFresh,Pure.fcServeOld,Pure.fcJoin,Pure.fcBackoff] <;>
      split_ifs <;> simp_all

/-- Mandatory callers join the existing promise exactly at its live slot,
    unless a forced read consumes the invalidation flag. -/
theorem mandatory_receipt (s : State) (r : Option Int) (elapsed : Int)
    (required : s.forced = true ∨ s.cached = none ∨ ∃ n, r = some n ∧ n ≤ 30) :
    let action := get s r elapsed
    (action.answer,action.started) =
      if s.pending.isSome && !s.forced then (.waitFor (s.pending.getD 0),none)
      else (.waitFor s.next,some (s.next,s.forced)) := by
  cases s with
  | mk c f n p l =>
    cases f <;> cases c <;> cases r <;> cases p <;>
      simp_all [get,refresh,Pure.fcRequired,Pure.fcJoin,Pure.fcFresh,Pure.fcServeOld] <;> split_ifs <;> simp_all <;> try omega

private theorem get_preserves_value (s : State) (r : Option Int) (elapsed : Int) :
    (get s r elapsed).nextState.cached = s.cached := by
  cases r <;> simp [get,refresh,beginCall] <;> split_ifs <;> rfl

/-- Settlements name the promise that actually registered the handlers.
    They clear pending even if another forced refresh has since started. -/
inductive Event
  | read (remaining : Option Int) (elapsed : Int)
  | invalidate
  | settle (ticket : Nat) (token : Option String)
  deriving Repr, DecidableEq

def step (s : State) : Event → State
  | .read r elapsed => (get s r elapsed).nextState
  | .invalidate => {s with cached := none, forced := true}
  | .settle id result =>
    if id ∈ s.live then
      {s with pending := none, live := s.live.erase id, cached := result.orElse (fun _ => s.cached)}
    else s

/-- Outer none means still waiting; inner none is the provider's rejection.
    The awaited promise returns its own result even after other clients run. -/
private def completion (s : State) (id : Nat) : Event → Option (Option String)
  | .settle n value => if id = n ∧ n ∈ s.live then some value else none
  | _ => none

def firstReply (s : State) (id : Nat) : List Event → Option (Option String)
  | [] => none
  | a::xs => (completion s id a).orElse fun _ => firstReply (step s a) id xs

def readResult (r : Read) (future : List Event) : Option (Option String) :=
  match r.answer with
  | .ready v => some (some v)
  | .waitFor id => firstReply r.nextState id future

theorem first_reply_iff (s : State) (id : Nat) (xs : List Event) (value : Option String) :
    firstReply s id xs = some value ↔ ∃ pre rest,
      xs = pre ++ .settle id value :: rest ∧ firstReply s id pre = none ∧
      id ∈ (pre.foldl step s).live := by
  induction xs generalizing s with
  | nil => simp [firstReply]
  | cons a xs ih =>
    cases h : completion s id a with
    | some v =>
      obtain rfl : a = .settle id v := by
        cases a with
        | read | invalidate => simp [completion] at h
        | settle n res => unfold completion at h; split at h <;> simp_all
      have live : id ∈ s.live := by simpa [completion] using h
      constructor
      · intro eq
        have same : v = value := by simpa [firstReply,h] using eq
        exact ⟨[],xs,by simp [same],rfl,live⟩
      · rintro ⟨pre,rest,eq,empty,_⟩
        cases pre with
        | nil => simp_all [firstReply]
        | cons p ps =>
          have same := (List.cons.inj eq).1
          subst p
          simp [firstReply,h] at empty
    | none =>
      simp only [firstReply,h,Option.orElse_none]
      constructor
      · intro tail
        obtain ⟨pre,rest,eq,empty,live⟩ := (ih _).mp tail
        exact ⟨a::pre,rest,by simp [eq],by simp [firstReply,h,empty],live⟩
      · rintro ⟨pre,rest,eq,empty,live⟩
        cases pre with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          simp only [List.foldl_nil] at live
          simp [completion,live] at h
        | cons p ps =>
          obtain ⟨rfl,tail⟩ := List.cons.inj eq
          exact (ih _).mpr ⟨ps,rest,tail,by simpa [firstReply,h] using empty,live⟩

/-- The operations which can actually change the cached credential. -/
def publication (s : State) : Event → Option (Option String)
  | .invalidate => some none
  | .settle id (some token) => if id ∈ s.live then some (some token) else none
  | _ => none

theorem step_value (s : State) (op : Event) :
    (step s op).cached = (publication s op).getD s.cached := by
  cases op with
  | read r elapsed => exact get_preserves_value s r elapsed
  | invalidate => rfl
  | settle id val => cases val <;> by_cases h : id ∈ s.live <;> simp [step,publication,h]

def publishers (s : State) : List Event → List (Option String)
  | [] => []
  | a::rest => (publication s a).toList ++ publishers (step s a) rest

theorem cached_after (s : State) (xs : List Event) :
    (xs.foldl step s).cached = (publishers s xs).getLast?.getD s.cached := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp only [publishers,List.getLast?_append,step_value]
    cases publication s a <;> cases (publishers (step s a) xs).getLast? <;> rfl

/-- Events are addressed by SDK auth-state identity, including callbacks of
    a clone that outlives replacement of the Pi module slot. -/
abbrev Table := Nat → State
def routed (table : Table) (op : Nat × Event) : Table :=
  fun id => if id = op.1 then step (table id) op.2 else table id
def forOwner (id : Nat) (ops : List (Nat × Event)) : List Event :=
  ops.filterMap fun (k,a) => if id = k then some a else none

theorem instance_history (id : Nat) (table : Table) (ops : List (Nat × Event)) :
    (ops.foldl routed table) id = (forOwner id ops).foldl step (table id) := by
  induction ops generalizing table with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨k,a⟩ := op
    rw [List.foldl_cons,ih]
    by_cases same : id = k <;> simp [routed,forOwner,same]

theorem returned_token_origin (p : Parent) (q : Request) (table : Table)
    (ops : List (Nat × Event)) (r : Option Int) (elapsed : Int) (v : String)
    (same : (acquire (some p) q).generation = p.generation)
    (ready : (get ((ops.foldl routed table) p.generation) r elapsed).answer = .ready v) :
    p.owner = q ∧
    ((publishers (table p.generation) (forOwner p.generation ops)).getLast?.getD
      (table p.generation).cached) = some v := by
  refine ⟨(same_auth_state_iff p q).mp same,?_⟩
  have h := ((ready_iff ..).mp ready).2.1
  rwa [instance_history,cached_after] at h

private theorem value_witness (s : State) (xs : List Event) (v : String)
    (mem : some v ∈ publishers s xs) :
    ∃ pre id tail, xs = pre ++ .settle id (some v) :: tail ∧ id ∈ (pre.foldl step s).live := by
  induction xs generalizing s with
  | nil => simp [publishers] at mem
  | cons a xs ih =>
    simp only [publishers,List.mem_append,Option.mem_toList] at mem
    rcases mem with now | later
    · cases a with
      | read | invalidate => simp [publication] at now
      | settle id val =>
        cases val with
        | none => simp [publication] at now
        | some token =>
          by_cases pending : id ∈ s.live
          · simp [publication,pending] at now
            exact ⟨[],id,xs,by simp [now],pending⟩
          · simp [publication,pending] at now
    · obtain ⟨pre,id,tail,eq,issued⟩ := ih _ later
      exact ⟨a::pre,id,tail,by simp [eq],issued⟩

/-- No initial credential is assumed. A value served to this clone must have
    been installed by a completed, genuinely outstanding refresh of this exact
    SDK auth state. Other cache instances may interleave arbitrary events. -/
theorem cold_return_has_refresh (old : Option Parent) (q : Request) (ops : List (Nat × Event))
    (r : Option Int) (elapsed : Int) (v : String)
    (served : (get ((ops.foldl routed (fun _ => {})) (acquire old q).generation) r elapsed).answer = .ready v) :
    (acquire old q).owner = q ∧
    ∃ pre id tail, forOwner (acquire old q).generation ops = pre ++ .settle id (some v) :: tail ∧
      id ∈ (pre.foldl step {}).live := by
  refine ⟨clone_owner old q,?_⟩
  have h := ((ready_iff ..).mp served).2.1
  rw [instance_history,cached_after] at h
  let xs := publishers {} (forOwner (acquire old q).generation ops)
  change xs.getLast?.getD none = some v at h
  cases last : xs.getLast? with
  | none => simp [last] at h
  | some val =>
    have eq : val = some v := by simpa [last] using h
    have member : val ∈ xs := List.mem_of_getLast? last
    exact value_witness _ _ _ (eq ▸ member)

theorem other_instances_private (id : Nat) (left right : List (Nat × Event))
    (a b : Table) (initial : a id = b id) (same : forOwner id left = forOwner id right) :
    (left.foldl routed a) id = (right.foldl routed b) id := by
  simp [instance_history,same,initial]

end HarnessSecurity.FederationTokenCache
