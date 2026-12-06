import MethodRefinements
import PermissionProof

namespace PermissionEntry.Methods
open HarnessSecurity

/-- Compose the generated post-hook and scheduler methods for a single Pi slot. -/
def piEntry (route : PiRoute) (blocked early caught late : Bool) : Option Bool := do
  let kind ← if caught then piFailure else piAfterHook blocked early
  match route with
  | .serial => piSerial kind
  | .parallel => piParallel kind late
  | .direct => piDirect kind

theorem pi_entry_result (route : PiRoute) (blocked early caught late : Bool) :
    piEntry route blocked early caught late = some (piMayEnter route blocked early caught late) := by
  cases route <;> cases caught <;>
    simp [piEntry,piMayEnter,MethodRefinements.piFailure,MethodRefinements.piAfterHook,
      MethodRefinements.piSerial,MethodRefinements.piParallel,MethodRefinements.piDirect]

theorem pi_veto_stops_entry (route : PiRoute) (early caught late : Bool) :
    piEntry route true early caught late = some false := by
  rw [pi_entry_result,pi_block_stops_body]

/-- The native entry check runs only after a dispatch verdict for this DSH slot. -/
def dshEntry (gate approval : String) (denied askCancelled late caught delegated aborted found : Bool) :
    Option Bool := do
  let decision ← dshEffective gate approval
  let kind ← if caught then dshFailure else dshPrepare decision denied askCancelled late
  if ← dshDispatch kind then dshNativeBody delegated aborted found else return false

theorem dsh_entry_result (gate approval : String) (denied askCancelled late caught delegated aborted found : Bool) :
    dshEntry gate approval denied askCancelled late caught delegated aborted found =
      some (dshMayEnter (Pure.dshEffective gate approval) denied askCancelled late caught delegated aborted found) := by
  cases caught <;>
    simp [dshEntry,dshMayEnter,dshMayDispatch,MethodRefinements.dshEffective,MethodRefinements.dshFailure,
      MethodRefinements.dshPrepare,MethodRefinements.dshDispatch,MethodRefinements.dshNativeBody] <;>
    split <;> simp_all

theorem dsh_denial_stops_entry (gate approval : String)
    (guardDenied askCancelled late caught delegated aborted found : Bool)
    (denied : gate = "deny" ∨ (gate = "ask" ∧ approval = "deny") ∨
      ((if gate = "ask" then approval else gate) = "allow" ∧ guardDenied = true)) :
    dshEntry gate approval guardDenied askCancelled late caught delegated aborted found = some false := by
  rw [dsh_entry_result,dsh_denial_stops_body _ _ _ _ _ _ _ _ _ denied]

end PermissionEntry.Methods
