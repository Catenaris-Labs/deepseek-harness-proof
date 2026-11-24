import Model.Session


/-!
Bounded liveness. Each property names an environment event set and a bound:
after the trigger, one event from the set reaches the good state, and later
events cannot leave it. None of them claims that the environment eventually
supplies such an event (a model stream may never return, a user may never
answer); those obligations stay with the environment.
-/

namespace Model.Liveness

/-! ### 3. A stopped call reaches a terminal phase with one notice -/

def Terminal : ChildPhase → Prop
  | .aborted | .completed _ => True
  | _ => False

/-! ### 4. A background job reaches a terminal buffer -/

def Settled : Option (Bool × List String) → Prop
  | none => True
  | some (live, _) => live = false

end Model.Liveness
