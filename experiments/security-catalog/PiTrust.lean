import «PiTrustProgram.types»
import Proofs

namespace HarnessSecurity.PiTrust
open Pure

/-- Cache key lookup, persistent lookup and both resource probes are separate
    observations. The stock launch has no explicit trust override. -/
def initial (cached stored : Option Bool) (protectedAtStart : Bool) : Bool :=
  if piNeedsTrustDecision false cached.isSome protectedAtStart then false
  else cached.getD (stored.getD (!protectedAtStart))

def resolved (stored : Option Bool) (protectedAtDecision ui selected positive : Bool) : Bool :=
  if protectedAtDecision then piStockTrust stored.isSome (stored.getD false) ui selected positive
  else stored.getD true

/-- Trust sampled at automatic resource discovery, once for each package pass. -/
def phases (cached stored : Option Bool) (protectedAtStart protectedAtDecision ui selected positive : Bool) :
    List Bool :=
  if piNeedsTrustDecision false cached.isSome protectedAtStart then
    [false, resolved stored protectedAtDecision ui selected positive]
  else [initial cached stored protectedAtStart]

theorem uncached_protected_starts_closed (stored : Option Bool) :
    initial none stored true = false := rfl

theorem cached_decision_controls_discovery (v : Bool) (stored : Option Bool) (p q ui selected positive : Bool) :
    phases (some v) stored p q ui selected positive = [v] := by
  cases p <;> rfl

theorem protected_project_discovery_requires_authority (stored : Option Bool) (ui selected positive : Bool) :
    true ∈ phases none stored true true ui selected positive ↔
      stored = some true ∨ (stored = none ∧ ui = true ∧ selected = true ∧ positive = true) := by
  cases stored with
  | none => cases ui <;> cases selected <;> cases positive <;> decide
  | some v => cases v <;> cases ui <;> cases selected <;> cases positive <;> decide

theorem no_resources_on_recheck (stored : Option Bool) (ui selected positive : Bool) :
    phases none stored true false ui selected positive = [false, stored.getD true] := rfl

/-- Both fields are well-typed scalar settings. Directory values here are
    already normalized; none distinguishes absence from an empty path. -/
structure SettingsView where
  dir : Option String
  policy : String

def startup (global project : SettingsView) : Option String × String :=
  (project.dir.orElse (fun _ => global.dir), piGlobalTrustPolicy global.policy)

theorem global_policy_is_independent_of_project (global a b : SettingsView) :
    (startup global a).2 = (startup global b).2 := rfl

theorem project_session_dir_precedes_global (global : SettingsView) (d p : String) :
    (startup global ⟨some d, p⟩).1 = some d := rfl

theorem absent_session_dir_inherits_global (global : SettingsView) (p : String) :
    (startup global ⟨none, p⟩).1 = global.dir := rfl

theorem untrusted_project_has_no_auto_resources : piProjectAutoKinds false = #[] := rfl

theorem project_prompt_requires_trust (trusted present globalPresent : Bool) :
    piPromptOrigin trusted present globalPresent = "project" ↔ trusted = true ∧ present = true := by
  cases trusted <;> cases present <;> cases globalPresent <;> decide

theorem pretrust_pass_excludes_project (stored : Option Bool) (q ui selected positive : Bool) :
    (phases none stored true q ui selected positive).map piProjectAutoKinds =
      [#[], piProjectAutoKinds (resolved stored q ui selected positive)] := rfl

/-- Entries for each canonical ancestor in the source's Object.keys order.
    The outer list starts with the selected cwd and ends at the root. -/
def nearest (levels : List (List (Option Bool))) : Option Bool :=
  levels.flatten.findSome? id

theorem nearest_local_decision_wins (v : Bool) (tail : List (Option Bool))
    (parents : List (List (Option Bool))) :
    nearest ((some v :: tail) :: parents) = some v := rfl

theorem empty_directory_inherits (parents : List (List (Option Bool))) :
    nearest ([] :: parents) = nearest parents := rfl

theorem null_alias_is_skipped (entries : List (Option Bool)) (parents : List (List (Option Bool))) :
    nearest ((none :: entries) :: parents) = nearest (entries :: parents) := rfl

theorem local_denial_blocks_inherited_trust (tail : List (Option Bool))
    (parents : List (List (Option Bool))) (ui selected positive : Bool) :
    phases none (nearest ((some false :: tail) :: parents)) true true ui selected positive = [false,false] := rfl

/-- File names are relative to cwd/.pi. Each ancestor sample records equality
    with the user's skills directory and the outcome of a directory probe. -/
def protectedResources (files : List String) (ancestors : List (Bool × Bool)) : Bool :=
  files.any (fun f => piTrustFiles.contains f) || ancestors.any (fun a => !a.1 && a.2)

theorem home_skills_do_not_trigger_project_trust (existsAtHome : Bool) :
    protectedResources [] [(true, existsAtHome)] = false := by cases existsAtHome <;> rfl

/-- Successful write acknowledgement observed at the trust-store API. -/
theorem implicit_reload_grant_exact (same trusted protectedNow readOk saved writeOk : Bool) :
    piReloadOutcome same trusted protectedNow readOk saved writeOk = "saved" ↔
      same = true ∧ trusted = true ∧ protectedNow = true ∧ readOk = true ∧
      saved = false ∧ writeOk = true := by
  cases same <;> cases trusted <;> cases protectedNow <;> cases readOk <;> cases saved <;> cases writeOk <;> decide

theorem existing_decision_survives_reload (writeOk : Bool) :
    piReloadOutcome true true true true true writeOk = "existing" := rfl

end HarnessSecurity.PiTrust
