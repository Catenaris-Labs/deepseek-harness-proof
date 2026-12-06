import PermissionIRProofs
import MethodPermissions

namespace PermissionEntry.Source
open Projected

def piEntry (route : PiRoute) (blocked early caught late : Bool) : Option Bool := do
  let kind ← if caught then eval_piFailure else eval_piAfterHook blocked early
  match route with
  | .serial => eval_piSerial kind
  | .parallel => eval_piParallel kind late
  | .direct => eval_piDirect kind

theorem pi_entry_agrees (route : PiRoute) (blocked early caught late : Bool) :
    piEntry route blocked early caught late = Methods.piEntry route blocked early caught late := by
  cases route <;> simp only [piEntry,Methods.piEntry,piFailure_eval_eq,piAfterHook_eval_eq,
    piSerial_eval_eq,piParallel_eval_eq,piDirect_eval_eq]

theorem pi_veto_stops_entry (route : PiRoute) (early caught late : Bool) :
    piEntry route true early caught late = some false := by
  rw [pi_entry_agrees,Methods.pi_veto_stops_entry]

def dshEntry (gate approval : String) (denied askCancelled late caught delegated aborted found : Bool) :
    Option Bool := do
  let decision ← eval_dshEffective gate approval
  let kind ← if caught then eval_dshFailure else eval_dshPrepare decision denied askCancelled late
  if ← eval_dshDispatch kind then eval_dshNativeBody delegated aborted found else return false

theorem dsh_entry_agrees (gate approval : String) (denied askCancelled late caught delegated aborted found : Bool) :
    dshEntry gate approval denied askCancelled late caught delegated aborted found =
      Methods.dshEntry gate approval denied askCancelled late caught delegated aborted found := by
  simp only [dshEntry,Methods.dshEntry,dshEffective_eval_eq,dshFailure_eval_eq,dshPrepare_eval_eq,
    dshDispatch_eval_eq,dshNativeBody_eval_eq]

theorem dsh_denial_stops_entry (gate approval : String)
    (guardDenied askCancelled late caught delegated aborted found : Bool)
    (denied : gate = "deny" ∨ (gate = "ask" ∧ approval = "deny") ∨
      ((if gate = "ask" then approval else gate) = "allow" ∧ guardDenied = true)) :
    dshEntry gate approval guardDenied askCancelled late caught delegated aborted found = some false := by
  rw [dsh_entry_agrees,Methods.dsh_denial_stops_entry _ _ _ _ _ _ _ _ _ denied]

end PermissionEntry.Source
