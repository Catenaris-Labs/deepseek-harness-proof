import RestrictionOwner
import «NestedCleanupProgram.def»

namespace HarnessSecurity.NestedCleanup

open RestrictionHistory
abbrev Handle := RestrictionOwner.Handle

inductive Ref where
  | wrapper (id : Nat)
  | host (id : Nat)
  deriving Repr, DecidableEq, BEq

/-- Events at the actual push, collect, final removal and clear statements.
    Wrapper ids denote objects, independently of labels and scope keys. -/
inductive Setup where
  | push (id : Nat)
  | collect (parent : Nat) (child : Ref)
  | remove (id : Nat)
  | clear (owner : Nat)
  deriving Repr, DecidableEq, BEq

structure Catalog where
  owner : Nat → Nat
  /-- Successfully installed restriction wrappers carry their registration token. -/
  token : Nat → Option Nat

def rootsAt (c : Catalog) (who : Nat) (xs : List Nat) : Setup → List Nat
  | .push id => if c.owner id = who then xs ++ [id] else xs
  | .collect parent (.wrapper id) => if c.owner parent = who then xs.filter (· != id) else xs
  | .collect _ (.host _) => xs
  | .remove id => if c.owner id = who then xs.filter (· != id) else xs
  | .clear which => if which = who then [] else xs

def roots (c : Catalog) (who : Nat) (history : List Setup) :=
  history.foldl (rootsAt c who) []

private theorem owned_roots (c : Catalog) (who : Nat) (history : List Setup) (xs : List Nat)
    (owned : ∀ n ∈ xs, c.owner n = who) :
    ∀ n ∈ history.foldl (rootsAt c who) xs, c.owner n = who := by
  induction history generalizing xs with
  | nil => exact owned
  | cons e es ih =>
    apply ih
    cases e with
    | push id =>
      by_cases eq : c.owner id = who <;> simp_all [rootsAt]
      grind
    | collect id child =>
      cases child with
      | host => exact owned
      | wrapper v => by_cases eq : c.owner id = who <;> simp_all [rootsAt]
    | remove id => by_cases eq : c.owner id = who <;> simp_all [rootsAt]
    | clear other => by_cases eq : other = who <;> simp_all [rootsAt]

theorem teardown_root (c : Catalog) (who : Nat) (events : List Setup) (id : Nat)
    (present : id ∈ roots c who events) : c.owner id = who :=
  owned_roots c who events [] (by simp) id present

/-- reverse() at teardown includes repeated yields of the same wrapper. -/
def children (events : List Setup) (parent : Nat) :=
  events.reverse.filterMap fun
    | .collect id child => if id = parent then some child else none
    | _ => none

theorem edge_iff (es : List Setup) (p : Nat) (x : Ref) :
    x ∈ children es p ↔ .collect p x ∈ es := by
  simp only [children,List.mem_filterMap,List.mem_reverse]
  constructor
  · rintro ⟨e,atEvent,edge⟩
    cases e <;> simp_all
  · intro h
    exact ⟨.collect p x,h,by simp⟩

inductive Reach (c : Catalog) (es : List Setup) (root : Nat) : Ref → Prop
  | start : Reach c es root (.wrapper root)
  | follow {p child} : Reach c es root (.wrapper p) → c.token p = none →
      .collect p child ∈ es → Reach c es root child

/-- At a raw restriction undo the listener may fail *after* removal.
    At a spent wrapper the observation is the result joined by runDisposable.
    Host callbacks can complete, reject or suspend the remaining chain. -/
inductive Reply | ok | fail | wait deriving Repr, DecidableEq, BEq
inductive Phase | running | waiting | failed deriving Repr, DecidableEq, BEq

structure Frame (α : Type) where
  pending : List α
  claimed : List Nat := []
  released : List Nat := []
  phase : Phase := .running
  deriving Repr, DecidableEq

abbrev Run := Frame Ref

def settle (s : Frame α) : Reply → Frame α
  | .ok => {s with phase := .running}
  | .wait => {s with phase := .waiting}
  | .fail => {s with phase := .failed, pending := []}

def tick (c : Catalog) (es : List Setup) (s : Run) (reply : Reply) : Run :=
  match s.phase with
  | .failed => s
  | .waiting => settle s reply
  | .running =>
    match s.pending with
    | [] => s
    | .host _ :: rest => settle {s with pending := rest} reply
    | .wrapper id :: rest =>
      if id ∈ s.claimed then settle {s with pending := rest} reply else
        match c.token id with
        | some _ => settle {s with pending := rest, claimed := id :: s.claimed, released := id :: s.released} reply
        | none => {s with pending := children es id ++ rest, claimed := id :: s.claimed}

def execute (c : Catalog) (es : List Setup) (root : Nat) (spent : List Nat) (schedule : List Reply) :=
  schedule.foldl (tick c es) ⟨[.wrapper root],spent,[],.running⟩

theorem callable_before_then (n o t i a : Bool) :
    nestedShape true n o t i a = some "callback" := rfl

theorem shape_method (f n o t i a : Bool) :
    nestedShape f n o t i a = some (Pure.nestedShape f n o t i a) := rfl

structure Valid (c : Catalog) (es : List Setup) (root : Nat) (s : Run) : Prop where
  pending : ∀ x ∈ s.pending, Reach c es root x
  released : ∀ x ∈ s.released, Reach c es root (.wrapper x) ∧ x ∈ s.claimed ∧ (c.token x).isSome = true
  once : s.released.Nodup

private theorem valid_settle (h : Valid c es root s) (reply : Reply) : Valid c es root (settle s reply) := by
  cases reply with
  | ok | wait => exact ⟨h.pending,h.released,h.once⟩
  | fail => exact ⟨by simp [settle],h.released,h.once⟩

private theorem valid_tick (h : Valid c es root s) (reply : Reply) : Valid c es root (tick c es s reply) := by
  cases phase : s.phase with
  | failed => simpa [tick,phase] using h
  | waiting => simpa [tick,phase] using valid_settle h reply
  | running =>
    cases queue : s.pending with
    | nil => simpa [tick,phase,queue] using h
    | cons x xs =>
      have first := h.pending x (by simp [queue])
      have rest : ∀ y ∈ xs, Reach c es root y := fun y hy => h.pending y (by simp [queue,hy])
      cases x with
      | host => simp only [tick,phase,queue]; exact valid_settle (s := {s with pending := xs}) ⟨rest,h.released,h.once⟩ reply
      | wrapper id =>
        by_cases seen : id ∈ s.claimed
        · simp only [tick,phase,queue,seen,ite_true]
          exact valid_settle (s := {s with pending := xs}) ⟨rest,h.released,h.once⟩ reply
        · simp only [tick,phase,queue,seen,ite_false]
          cases kind : c.token id with
          | none =>
            constructor
            · rintro y hy
              rcases List.mem_append.mp hy with fromGroup | fromRest
              · exact .follow first kind ((edge_iff ..).mp fromGroup)
              · exact rest y fromRest
            · intro y hy
              obtain ⟨path,claim,source⟩ := h.released y hy
              exact ⟨path,List.mem_cons_of_mem _ claim,source⟩
            · exact h.once
          | some token =>
            apply valid_settle
            refine ⟨rest,?_,List.nodup_cons.mpr ⟨fun prior => seen (h.released id prior).2.1,h.once⟩⟩
            intro y hy
            rcases List.mem_cons.mp hy with eq | prior
            · subst y; exact ⟨first,by simp,by simp [kind]⟩
            · obtain ⟨path,claim,source⟩ := h.released y prior
              exact ⟨path,List.mem_cons_of_mem _ claim,source⟩

theorem execution_valid (c : Catalog) (es : List Setup) (root : Nat) (spent : List Nat) (schedule : List Reply) :
    Valid c es root (execute c es root spent schedule) := by
  have fold (s : Run) (valid : Valid c es root s) : Valid c es root (schedule.foldl (tick c es) s) := by
    induction schedule generalizing s with
    | nil => exact valid
    | cons e rest ih => exact ih _ (valid_tick valid e)
  exact fold _ ⟨by simp [Reach.start],by simp,by simp⟩

/-- Every reachable restriction is owned by the root fiber or its path
    contains an actual collection of a wrapper issued by a different fiber. -/
theorem crossing_aux (c : Catalog) (es : List Setup) (root : Nat) {x : Ref}
    (reach : Reach c es root x) :
    ∀ n, x = .wrapper n → c.owner n = c.owner root ∨
      ∃ p q, Reach c es root (.wrapper p) ∧ .collect p (.wrapper q) ∈ es ∧ c.owner p ≠ c.owner q := by
  induction reach with
  | start => intro n eq; cases eq; exact .inl rfl
  | @follow p child prev _ edge ih =>
    intro n eq
    subst child
    rcases ih p rfl with eq | cross
    · by_cases same : c.owner p = c.owner n
      · exact .inl (same.symm.trans eq)
      · exact .inr ⟨p,n,prev,edge,same⟩
    · exact .inr cross

theorem foreign_release_source (c : Catalog) (es : List Setup) (root who : Nat) (spent : List Nat)
    (schedule : List Reply) (id : Nat) (held : root ∈ roots c who es)
    (released : id ∈ (execute c es root spent schedule).released) (foreignOwner : c.owner id ≠ who) :
    ∃ p q, Reach c es root (.wrapper p) ∧ .collect p (.wrapper q) ∈ es ∧ c.owner p ≠ c.owner q := by
  have reachable := ((execution_valid ..).released id released).1
  rcases crossing_aux c es root reachable id rfl with same | witness
  · exact (foreignOwner (same.trans (teardown_root c who es root held))).elim
  · exact witness

def handles (c : Catalog) (s : Run) : List Handle :=
  s.released.reverse.filterMap fun id => (c.token id).map fun t => ⟨c.owner id,t⟩

theorem mask_survives (c : Catalog) (es : List Setup) (root : Nat) (spent : List Nat) (schedule : List Reply)
    (state : RestrictionOwner.State) (b : RestrictionHistory.Binding) (present : b ∈ RestrictionOwner.live state)
    (separate : ∀ id, Reach c es root (.wrapper id) → c.token id ≠ some b.token) :
    b ∈ RestrictionOwner.live ((handles c (execute c es root spent schedule)).foldl RestrictionOwner.release state) := by
  rw [RestrictionOwner.release_batch,List.mem_filter]
  refine ⟨present,?_⟩
  cases test : ((handles c (execute c es root spent schedule)).map RestrictionOwner.Handle.token).contains b.token with
  | false => rfl
  | true =>
    obtain ⟨h,mem,atToken⟩ := List.mem_map.mp (List.contains_iff_mem.mp test)
    obtain ⟨id,fromRelease,eq⟩ := List.mem_filterMap.mp mem
    have reachable := ((execution_valid ..).released id (List.mem_reverse.mp fromRelease)).1
    cases kind : c.token id with
    | none => simp [kind] at eq
    | some t =>
      simp [kind] at eq
      subst h
      exact (separate id reachable (by simpa only [kind,Option.some.injEq] using atToken)).elim

end HarnessSecurity.NestedCleanup
