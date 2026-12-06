import ChildRollback
import RestoredRestriction
import ChildStart

namespace HarnessSecurity.SetupRollback

open RestrictionHistory RestoredRestriction

def permitsPublication : Entry → Bool
  | .skipped => true
  | .ran s => s.fault.isNone
  | _ => false

/-- Other startup prerequisites succeed and the creation signal stays live.
    The session announcement precedes composition. A failed setup cancels
    with keepInbox in the factory catch before entry to the agent registry. -/
def coldTrace (rows : List Row) (inherited : Nat) (history : List Event) (scope : Nat)
    (known : List String) (uid unloading other : Bool) (start stop : List Listener) :=
  match historical rows inherited with
  | none => []
  | some filter =>
    let ok := permitsPublication (child history scope known filter uid unloading other start stop)
    ["sessionAnnounced"] ++ (if ok then ChildStart.publication true true else ["cancelKeepInbox"])

theorem failed_restore_never_publishes (rows : List Row) (inherited : Nat) (history : List Event)
    (scope : Nat) (f : ToolScope.Filter) (known : List String) (other : Bool)
    (start stop : List Listener) (saved : historical rows inherited = some (some f))
    (accepted : check ⟨some scope,f,known⟩ = "accepted") (failed : ∃ l ∈ start, l.exitKind = .raised) :
    coldTrace rows inherited history scope known true false other start stop = ["sessionAnnounced","cancelKeepInbox"] ∧
    ∃ out, child history scope known (some f) true false other start stop = .ran out ∧
      out.live = replay (history.length+1+(notice start).edits.length+1)
        (replay (history.length+1) (active history) (notice start).edits) (notice stop).edits ∧
      out.undos = 1 := by
  have exactState := failed_setup history scope f other (notice start) (notice stop) ((notify_throws_iff ..).mpr failed)
  obtain ⟨out,ran,live,once,_⟩ := child_failure history scope f known other start stop accepted failed
  refine ⟨?_,out,ran,live,once⟩
  simp [coldTrace,saved,child,accepted,Pure.effectAllows,permitsPublication,exactState.2.2.2.2.1]

theorem restored_entry_iff (rows : List Row) (inherited : Nat) (history : List Event)
    (scope : Nat) (known : List String) (other : Bool) (start stop : List Listener) :
    "agentEnter" ∈ coldTrace rows inherited history scope known true false other start stop ↔
      historical rows inherited = some none ∨ ∃ f, historical rows inherited = some (some f) ∧
        check ⟨some scope,f,known⟩ = "accepted" ∧ ∀ l ∈ start, l.exitKind ≠ .raised := by
  cases saved : historical rows inherited with
  | none => simp [coldTrace,saved]
  | some filter =>
    cases filter with
    | none => simp [coldTrace,saved,permitsPublication,child,ChildStart.publication,Pure.dsPublish]
    | some f =>
      by_cases accepted : check ⟨some scope,f,known⟩ = "accepted"
      · by_cases bad : ∃ l ∈ start, l.exitKind = .raised
        · have stopped := (failed_restore_never_publishes rows inherited history scope f known other start stop saved accepted bad).1
          simpa [stopped,saved,accepted] using bad
        · have ok : (notice start).throws = false := by
            cases e : (notice start).throws with
            | false => rfl
            | true => exact (bad ((notify_throws_iff ..).mp e)).elim
          simp [coldTrace,saved,child,accepted,Pure.effectAllows,permitsPublication,install,RollbackOrder.install,
            initial,act,ok,ChildStart.publication,Pure.dsPublish]
          exact fun l mem eq => bad ⟨l,mem,eq⟩
      · simp [coldTrace,saved,child,accepted,permitsPublication]

end HarnessSecurity.SetupRollback
