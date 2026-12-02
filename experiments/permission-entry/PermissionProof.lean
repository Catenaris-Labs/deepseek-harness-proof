import «PermissionProgram.types»

namespace PermissionEntry

inductive PiRoute | serial | parallel | direct

/-- One occurrence, identified by its scheduler slot. At each entry we
    observe permission to invoke the body, before considering its return. -/
def piMayEnter (route : PiRoute) (blocked abortedAtHook caught abortedAtJob : Bool) : Bool :=
  let kind := if caught then Pure.piFailure else Pure.piAfterHook blocked abortedAtHook
  match route with
  | .serial => Pure.piSerial kind
  | .parallel => Pure.piParallel kind abortedAtJob
  | .direct => Pure.piDirect kind

theorem pi_block_stops_body (route : PiRoute) (abortedAtHook caught abortedAtJob : Bool) :
    piMayEnter route true abortedAtHook caught abortedAtJob = false := by
  cases route <;> cases abortedAtHook <;> cases caught <;> rfl

/-- Dispatch is necessary for the native scheduler to invoke a registered
    tool body. Refusing dispatch therefore suffices for any around-wrapper
    continuation, tool lookup result, or later cancellation. -/
def dshMayDispatch (decision : String) (guardDenied cancelledAsk cancelledLate caught : Bool) : Bool :=
  Pure.dshDispatch (if caught then Pure.dshFailure else
    Pure.dshPrepare decision guardDenied cancelledAsk cancelledLate)

theorem dsh_denial_stops_dispatch (decision : String)
    (guardDenied cancelledAsk cancelledLate caught : Bool)
    (denied : decision = "deny" ∨ (decision = "allow" ∧ guardDenied = true)) :
    dshMayDispatch decision guardDenied cancelledAsk cancelledLate caught = false := by
  rcases denied with rfl | ⟨rfl, rfl⟩ <;>
    cases caught <;> cases cancelledAsk <;> rfl

def dshMayEnter (decision : String) (guardDenied cancelledAsk cancelledLate caught
    delegated aborted found : Bool) : Bool :=
  dshMayDispatch decision guardDenied cancelledAsk cancelledLate caught &&
    Pure.dshNativeBody delegated aborted found

private theorem effective_denial_stops_body (decision : String)
    (guardDenied cancelledAsk cancelledLate caught delegated aborted found : Bool)
    (denied : decision = "deny" ∨ (decision = "allow" ∧ guardDenied = true)) :
    dshMayEnter decision guardDenied cancelledAsk cancelledLate caught delegated aborted found = false := by
  unfold dshMayEnter
  rw [dsh_denial_stops_dispatch _ _ _ _ _ denied]
  rfl

/-- Cover direct policy denial, an ask resolved to denial, and a guard
    denial after an allow. All three are final for this particular slot. -/
theorem dsh_denial_stops_body (gate approval : String)
    (guardDenied cancelledAsk cancelledLate caught delegated aborted found : Bool)
    (denied : gate = "deny" ∨ (gate = "ask" ∧ approval = "deny") ∨
      (Pure.dshEffective gate approval = "allow" ∧ guardDenied = true)) :
    dshMayEnter (Pure.dshEffective gate approval) guardDenied cancelledAsk cancelledLate caught
      delegated aborted found = false := by
  apply effective_denial_stops_body
  rcases denied with h | ⟨h, a⟩ | g
  · exact Or.inl (by subst gate; rfl)
  · exact Or.inl (by subst gate; subst approval; rfl)
  · exact Or.inr g

-- Both projections admit an allowed call on a normal path.
example (route : PiRoute) : piMayEnter route false false false false = true := by cases route <;> rfl
example : dshMayEnter "allow" false false false false true false true = true := rfl

#print axioms pi_block_stops_body
#print axioms dsh_denial_stops_body
end PermissionEntry
