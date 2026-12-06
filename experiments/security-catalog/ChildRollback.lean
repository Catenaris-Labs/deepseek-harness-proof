import SetupRollback

namespace HarnessSecurity.SetupRollback

open RestrictionHistory

/-- emit invokes a snapshotted listener synchronously and ignores its return
    value. A throw exits the loop; a later promise rejection does not. -/
inductive Exit | normal | rejectedPromise | raised deriving DecidableEq, BEq, Repr

structure Listener where
  edits : List Event := []
  unload : Bool := false
  exitKind : Exit := .normal
  deriving Repr

def visited : List Listener → List Listener
  | [] => []
  | l::ls => if l.exitKind = .raised then [l] else l :: visited ls

def notice (ls : List Listener) : Notice :=
  let seen := visited ls
  ⟨seen.flatMap Listener.edits,seen.any Listener.unload,seen.any (fun l => decide (l.exitKind = .raised))⟩

theorem notify_throws_iff (ls : List Listener) :
    (notice ls).throws = true ↔ ∃ l ∈ ls, l.exitKind = .raised := by
  induction ls with
  | nil => simp [notice,visited]
  | cons l ls ih =>
    by_cases err : l.exitKind = .raised <;> simp_all [notice,visited,List.any_eq_true]

theorem visits_until_throw (before after : List Listener) (bad : Listener)
    (ok : ∀ l ∈ before, l.exitKind ≠ .raised) (err : bad.exitKind = .raised) :
    visited (before ++ bad::after) = before ++ [bad] := by
  induction before with
  | nil => simp [visited,err]
  | cons l ls ih =>
    have head := ok l (by simp)
    have rest := ih (fun x mem => ok x (List.mem_cons_of_mem _ mem))
    simp [visited,head,rest]

inductive Entry
  | skipped
  | rejected
  | inactive
  | ran (result : Frame)

def child (history : List Event) (scope : Nat) (known : List String) (filter : Option ToolScope.Filter)
    (uid unloading other : Bool) (start stop : List Listener) : Entry :=
  match filter with
  | none => .skipped
  | some f =>
    if check ⟨some scope,f,known⟩ ≠ "accepted" then .rejected
    else if Pure.effectAllows uid unloading then
      .ran (install (target history scope f other) (notice start) (notice stop) (initial history))
    else .inactive

/-- In the pinned child composition, an observer seeing the installation
    can already see its denial. Requires an inherited tool without a local
    shadow, on a path containing the installation scope. -/
theorem install_notice_denies (history : List Event) (scope : Nat) (f : ToolScope.Filter) (other : Bool)
    (start stop : Notice) (key : String) (g : Option (ToolScope.Registration α))
    (a : List (Nat × Option (ToolScope.Registration α))) (o : Nat × Option (ToolScope.Registration α))
    (own : o.2 = none) (onPath : scope ∈ (a ++ [o]).map Prod.fst) (denied : ToolScope.permits f key = false) :
    let out := install (target history scope f other) start stop (initial history)
    ∃ live, out.seen.head? = some (.installing,live) ∧ view live key g a o = none := by
  let live := active history ++ [⟨history.length,scope,f⟩]
  refine ⟨live,?_,?_⟩
  · cases result : start.throws <;> simp [install,cleanup,RollbackOrder.install,RollbackOrder.rollback,
      initial,target,act,live,result]
  · cases selected : view live key g a o with
    | none => rfl
    | some entry =>
      rcases (view_iff ..).mp selected with localEntry | ⟨_,_,pass⟩
      · simp [own] at localEntry
      · have block := pass ⟨history.length,scope,f⟩ (by simp [live]) onPath
        simp [denied] at block

/-- The resolver enumerates the initially visible names. Subsequent identity
    rechecks may remove candidates but cannot introduce one hidden when the
    observer acquired its step, even if the installation later rolls back. -/
def rowsAt (d : Directory) (live : List Binding) (candidates : List StepAdmission.Candidate) :=
  candidates.filter (fun c => (identityAt d live c.name).isSome)

theorem listener_step_excludes (history : List Event) (scope : Nat) (f : ToolScope.Filter) (other : Bool)
    (start stop : Notice) (key : String) (d : Directory) (own : (d.own key).2 = none)
    (path : scope ∈ ((d.ancestors key) ++ [d.own key]).map Prod.fst) (denied : ToolScope.permits f key = false) :
    let out := install (target history scope f other) start stop (initial history)
    ∃ live, out.seen.head? = some (.installing,live) ∧
      ∀ (candidates admitted : List StepAdmission.Candidate) (aborted closed : Bool) (owner reader : Nat)
        (now : String → Option StepAdmission.Identity),
        StepAdmission.resolve aborted (rowsAt d live candidates) = some admitted →
        ∀ c ∈ StepAdmission.view closed owner reader now admitted, c.name ≠ key := by
  obtain ⟨live,first,hidden⟩ := install_notice_denies history scope f other start stop key
    (d.global key) (d.ancestors key) (d.own key) own path denied
  refine ⟨live,first,?_⟩
  intro cs admitted aborted closed owner reader now got c usable same
  have initialRow := ((StepAdmission.usable_iff _ _ _ _ _ _ _ got _).mp usable).2.2.1
  have visible := (List.mem_filter.mp initialRow).2
  simp [identityAt,same,hidden] at visible

/-- A failed admitted child-mask installation has exactly the live rules
    from the invoked listeners' edits, also when its cleanup listener throws.
    The next queued unload cannot replay this undo. -/
theorem child_failure (history : List Event) (scope : Nat) (f : ToolScope.Filter) (known : List String)
    (other : Bool) (start stop : List Listener) (accepted : check ⟨some scope,f,known⟩ = "accepted")
    (throws : ∃ l ∈ start, l.exitKind = .raised) :
    ∃ out, child history scope known (some f) true false other start stop = .ran out ∧
      out.live = replay (history.length+1+(notice start).edits.length+1)
        (replay (history.length+1) (active history) (notice start).edits) (notice stop).edits ∧
      out.undos = 1 ∧ out.owned = false ∧
      drain (target history scope f other) (notice stop) out = out := by
  have result := failed_setup history scope f other (notice start) (notice stop) ((notify_throws_iff ..).mpr throws)
  exact ⟨_,by simp [child,accepted,Pure.effectAllows],result.1,result.2.1,result.2.2.2.1,result.2.2.2.2.2⟩

end HarnessSecurity.SetupRollback
