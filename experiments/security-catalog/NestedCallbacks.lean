import NestedCompletion

namespace HarnessSecurity.NestedCleanup

/-- Awaiting a successful effect returns disposeAsync, a different function
    with the same runner. An arbitrary callback has its own host identity. -/
inductive Callback | direct (id : Nat) | awaited (id : Nat) | host (id : Nat)
  deriving Repr, DecidableEq, BEq

def Callback.target : Callback → Ref
  | .direct id | .awaited id => .wrapper id
  | .host id => .host id

inductive Registration | push (id : Nat) | collect (parent : Nat) (cb : Callback)
  | remove (id : Nat) | clear (owner : Nat)
  deriving Repr, DecidableEq, BEq

def graphEvent : Registration → Setup
  | .push id => .push id
  | .remove id => .remove id
  | .clear who => .clear who
  | .collect p cb => .collect p cb.target

/-- The awaited alias was never pushed onto the owner's table. Deleting it
    has the same table effect as deleting any unregistered host callback. -/
def tableEvent : Registration → Setup
  | .collect p (.awaited id) => .collect p (.host id)
  | e => graphEvent e

def callbacks (es : List Registration) (p : Nat) :=
  es.reverse.filterMap fun
    | .collect parent cb => if p = parent then some cb else none
    | _ => none

theorem callback_edges (es : List Registration) (p : Nat) :
    (callbacks es p).map Callback.target = children (es.map graphEvent) p := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | collect q cb => by_cases eq : p = q <;> simp_all [callbacks,children,graphEvent,List.reverse_cons,eq_comm]
    | _ => simpa [callbacks,children,graphEvent,List.reverse_cons] using ih

theorem alias_retained (c : Catalog) (who p id : Nat) (es : List Registration) :
    roots c who ((es ++ [Registration.collect p (.awaited id)]).map tableEvent) = roots c who (es.map tableEvent) := by
  simp [roots,tableEvent,rootsAt,List.foldl_append]

abbrev CallState := Frame Callback

def erase (s : CallState) : Run :=
  ⟨s.pending.map Callback.target,s.claimed,s.released,s.phase⟩

private theorem erase_settle (s : CallState) (r : Reply) :
    erase (settle s r) = settle (erase s) r := by cases r <;> rfl

/-- Only runDisposable(wrapper) joins an existing effectInertia promise.
    disposeAsync() called again returns immediately without consulting it. -/
def effective (s : CallState) (r : Reply) : Reply :=
  match s.phase,s.pending with
  | .running,.awaited id :: _ => if id ∈ s.claimed then .ok else r
  | _,_ => r

private def callWrapper (c : Catalog) (es : List Registration) (s : CallState) (id : Nat)
    (tail : List Callback) (oldReply firstReply : Reply) : CallState :=
  if id ∈ s.claimed then settle {s with pending := tail} oldReply else
    match c.token id with
    | some _ => settle {s with pending := tail,claimed := id::s.claimed,released := id::s.released} firstReply
    | none => {s with pending := callbacks es id ++ tail,claimed := id::s.claimed}

def dispatch (c : Catalog) (es : List Registration) (s : CallState) (r : Reply) : CallState :=
  match s.phase with
  | .failed => s
  | .waiting => settle s r
  | .running =>
    match s.pending with
    | [] => s
    | .host _ :: tail => settle {s with pending := tail} r
    | .direct id :: tail => callWrapper c es s id tail r r
    | .awaited id :: tail => callWrapper c es s id tail .ok r

theorem dispatch_refines (c : Catalog) (es : List Registration) (s : CallState) (r : Reply) :
    erase (dispatch c es s r) = tick c (es.map graphEvent) (erase s) (effective s r) := by
  cases s with | mk todo seen removed phase =>
    cases phase with
    | failed => rfl
    | waiting => exact erase_settle _ _
    | running =>
      cases todo with
      | nil => rfl
      | cons x xs =>
        cases x with
        | host => cases r <;> rfl
        | direct id | awaited id =>
          by_cases done : id ∈ seen <;> cases kind : c.token id <;> cases r <;>
            simp [dispatch,callWrapper,tick,erase,effective,Callback.target,done,kind,settle,callback_edges]

def runCalls (c : Catalog) (es : List Registration) (s : CallState) (rs : List Reply) :=
  rs.foldl (dispatch c es) s

def observations (c : Catalog) (es : List Registration) (s : CallState) : List Reply → List Reply
  | [] => []
  | r::rs => effective s r :: observations c es (dispatch c es s r) rs

theorem run_refines (c : Catalog) (es : List Registration) (s : CallState) (rs : List Reply) :
    erase (runCalls c es s rs) = (observations c es s rs).foldl (tick c (es.map graphEvent)) (erase s) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simpa only [runCalls,observations,List.foldl_cons,dispatch_refines] using ih (dispatch c es s r)

private theorem effective_ok (s : CallState) : effective s .ok = .ok := by
  cases s with | mk xs _ _ ph =>
    cases ph <;> cases xs with
    | nil => rfl
    | cons x _ => cases x <;> simp [effective]

private theorem all_ok (c : Catalog) (es : List Registration) (s : CallState) (n : Nat) :
    observations c es s (List.replicate n .ok) = List.replicate n .ok := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,observations,effective_ok,ih]

def startAt (root : Nat) (spent : List Nat) : CallState := ⟨[.direct root],spent,[],.running⟩

theorem settled_callbacks (c : Catalog) (es : List Registration) (root id : Nat) :
    let graph := es.map graphEvent
    let start := startAt root []
    let out := runCalls c es start (List.replicate (budget graph (erase start)) .ok)
    (erase out).pending = [] ∧ out.released.Nodup ∧
      (id ∈ out.released ↔ Reach c graph root (.wrapper id) ∧ (c.token id).isSome = true) := by
  dsimp only
  have eq := run_refines c es (startAt root []) (List.replicate (budget (es.map graphEvent) (erase (startAt root []))) .ok)
  rw [all_ok] at eq
  let property (out : Run) := out.pending = [] ∧ out.released.Nodup ∧
    (id ∈ out.released ↔ Reach c (es.map graphEvent) root (.wrapper id) ∧ (c.token id).isSome = true)
  change property (erase (runCalls c es (startAt root []) _))
  rw [eq]
  exact normal_release_iff c (es.map graphEvent) root id

/-- A removal on a foreign fiber's teardown chain must cross a concrete
    collected wrapper or its awaited alias, even for partial/failed schedules. -/
theorem foreign_callback (c : Catalog) (es : List Registration) (root who id : Nat) (spent : List Nat)
    (rs : List Reply) (held : root ∈ roots c who (es.map tableEvent))
    (member : id ∈ (runCalls c es (startAt root spent) rs).released) (foreignOwner : c.owner id ≠ who) :
    ∃ p q, Reach c (es.map graphEvent) root (.wrapper p) ∧ c.owner p ≠ c.owner q ∧
      (.collect p (.direct q) ∈ es ∨ .collect p (.awaited q) ∈ es) := by
  have eq := run_refines c es (startAt root spent) rs
  have valid := execution_valid c (es.map graphEvent) root spent (observations c es (startAt root spent) rs)
  have member' : id ∈ (erase (runCalls c es (startAt root spent) rs)).released := member
  rw [eq] at member'
  have reach := (valid.released id member').1
  rcases crossing_aux c _ root reach id rfl with same | ⟨p,q,reachable,edge,diff⟩
  · exact (foreignOwner (same.trans (teardown_root c who _ root held))).elim
  · refine ⟨p,q,reachable,diff,?_⟩
    obtain ⟨e,source,tag⟩ := List.mem_map.mp edge
    cases e with
    | collect parent cb => cases cb <;> simp_all [graphEvent,Callback.target]
    | _ => cases tag

open RestrictionHistory in
/-- With tool registrations and scope ancestry fixed, a change in the public
    result must trace to a released, reachable mask that really denied the key. -/
theorem visible_after_callbacks (c : Catalog) (es : List Registration) (root : Nat)
    (spent : List Nat) (rs : List Reply) (state : RestrictionOwner.State) (key : String)
    (g : Option (ToolScope.Registration α)) (a : List (Nat × Option (ToolScope.Registration α)))
    (o : Nat × Option (ToolScope.Registration α)) (r : ToolScope.Registration α)
    (before : view (RestrictionOwner.live state) key g a o ≠ some r)
    (after : view (RestrictionOwner.live ((handles c (erase (runCalls c es (startAt root spent) rs))).foldl
      RestrictionOwner.release state)) key g a o = some r) :
    ∃ b ∈ RestrictionOwner.live state, b.scope ∈ (a ++ [o]).map Prod.fst ∧
      ToolScope.permits b.filter key = false ∧ ∃ id ∈ (runCalls c es (startAt root spent) rs).released,
      c.token id = some b.token ∧ Reach c (es.map graphEvent) root (.wrapper id) := by
  rw [RestrictionOwner.release_batch,view_iff] at after
  have was := fun h => before ((view_iff ..).mpr h)
  rcases after with own | ⟨own,near,passes⟩
  · exact (was (Or.inl own)).elim
  · by_contra! missing
    apply was
    refine Or.inr ⟨own,near,?_⟩
    intro b live onPath
    let out := runCalls c es (startAt root spent) rs
    by_cases removed : b.token ∈ (handles c (erase out)).map RestrictionOwner.Handle.token
    · obtain ⟨h,member,atToken⟩ := List.mem_map.mp removed
      obtain ⟨id,inRev,atHandle⟩ := List.mem_filterMap.mp member
      have fired : id ∈ out.released := List.mem_reverse.mp inRev
      have fired' : id ∈ (erase out).released := fired
      change id ∈ (erase (runCalls c es (startAt root spent) rs)).released at fired'
      rw [run_refines] at fired'
      have reach := ((execution_valid c (es.map graphEvent) root spent _).released id fired').1
      cases kind : c.token id with
      | none => simp [kind] at atHandle
      | some t =>
        simp [kind] at atHandle
        subst h
        cases denies : ToolScope.permits b.filter key with
        | true => rfl
        | false => exact (missing b live onPath denies id fired (kind.trans (congrArg some atToken)) reach).elim
    · exact passes b (List.mem_filter.mpr ⟨live,by simpa [List.contains_iff_mem] using removed⟩) onPath

end HarnessSecurity.NestedCleanup
