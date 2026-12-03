import Presets
import «DefaultPresetProgram.types»

namespace HarnessSecurity.DefaultPreset
open Pure Remote

/-- Scalar projection of the stock permission form. A missing value reads the inherited base. -/
inductive Input where
  | update (value : Option String)
  | replace (value : Option String)
  | mutate (ops : List (Option String))
  deriving Repr, DecidableEq

def methodName : Input → String
  | .update _ => defaultUpdate
  | .replace _ => defaultReplace
  | .mutate _ => defaultMutate

def action (input : Input) := "settings/" ++ methodName input

/-- No outer value means this request leaves the previous field alone.
    The stock base profile omits defaultPreset, so unset restores absence. -/
def assignment : Input → Option (Option String)
  | .update x => x.map some
  | .replace x => some x
  | .mutate ops => ops.getLast?

structure Attempt where
  input : Input
  expected : Option Int
  actual : Int
  owner : Bool
  available : Bool
  policy : Remote.Snapshot
  /-- Publication succeeded and this edit became effective in the live form. -/
  published : Bool

/-- Settings revisions start at zero. At 2^53 a JS Number increment rounds
    to the same even representable integer. Counts reached by unit increments stop there. -/
def revisionAfter (prior : Nat) (rawChanged : Bool) :=
  if rawChanged then min (prior+1) (2^53) else prior

theorem competing_stale_revision (a : Attempt) (revision : Nat) (safe : revision < 2^53)
    (sent : a.expected = some (Int.ofNat revision))
    (observed : a.actual = Int.ofNat (revisionAfter revision true)) : a.expected ≠ some a.actual := by
  have step : revisionAfter revision true = revision+1 := Nat.min_eq_left safe
  rw [sent,observed,step]
  intro equal
  exact (Nat.ne_of_lt (Nat.lt_succ_self revision)) (Int.ofNat.inj (Option.some.inj equal))

def admitted (a : Attempt) := gate a.owner (action a.input) [] a.available a.policy

def cleared (a : Attempt) := admitted a && !defaultRevisionConflict a.expected.isSome (a.expected.getD 0) a.actual

def accepts (a : Attempt) := cleared a && a.published

def effectiveWrite (a : Attempt) := if accepts a then assignment a.input else none

/-- History order is newest first, at the serialized edit boundary. -/
def after (initial : Option String) : List Attempt → Option String
  | [] => initial
  | a :: older => (effectiveWrite a).getD (after initial older)

def canWrite (a : Attempt) : Prop :=
  a.owner = true ∨ (a.available = true ∧ permittedAt a.policy (action a.input) 0 global)

theorem global_authority_iff (a : Attempt) : admitted a = true ↔ canWrite a := by
  have ordinary : action a.input ≠ "remoteAccess/follow" := by cases a.input <;> simp [action,methodName,defaultUpdate,defaultReplace,defaultMutate]
  simp [admitted,gate,callResources,collectGroups,dshRemoteException,ordinary,resourceChecks,canWrite,
    permittedAt,Option.any_eq_true,scan_iff_authorized]

theorem accepted_iff (a : Attempt) :
    accepts a = true ↔ canWrite a ∧ (a.expected = none ∨ a.expected = some a.actual) ∧ a.published = true := by
  cases h : a.expected with
  | none => simp [accepts,cleared,global_authority_iff,defaultRevisionConflict,h]
  | some n => by_cases eq : n = a.actual <;> simp_all [accepts,cleared,global_authority_iff,defaultRevisionConflict,Ne.symm]

theorem newest_deciding_edit (initial : Option String) (history : List Attempt) :
    after initial history = (history.findSome? effectiveWrite).getD initial := by
  induction history with
  | nil => rfl
  | cons a rest ih => cases h : effectiveWrite a <;> simp [after,List.findSome?,h,ih]

theorem write_provenance (initial : Option String) (history : List Attempt) (v : Option String)
    (read : after initial history = v) :
    initial = v ∨ ∃ a ∈ history, canWrite a ∧ (a.expected = none ∨ a.expected = some a.actual) ∧
      a.published = true ∧ assignment a.input = some v := by
  induction history with
  | nil => exact Or.inl read
  | cons a rest ih =>
    cases h : effectiveWrite a with
    | none =>
      rcases ih (by simpa [after,h] using read) with eq|⟨r,mem,auth⟩
      · exact Or.inl eq
      · exact Or.inr ⟨r,List.mem_cons_of_mem _ mem,auth⟩
    | some x =>
      have eq : x = v := by simpa [after,h] using read
      subst x
      cases ok : accepts a with
      | false => simp [effectiveWrite,ok] at h
      | true =>
        obtain ⟨auth,rev,pub⟩ := (accepted_iff a).mp ok
        exact Or.inr ⟨a,List.mem_cons_self ..,auth,rev,pub,by simpa [effectiveWrite,ok] using h⟩

theorem stale_edit_has_no_effect (a : Attempt) (rev : Int) (sent : a.expected = some rev)
    (stale : rev ≠ a.actual) : effectiveWrite a = none := by
  have h : accepts a ≠ true := by simp [accepted_iff,sent,stale]
  simp [effectiveWrite,h]

def stock : List (String × Presets.Bundle) :=
  stockPresetNames.toList.zip (List.zipWith Presets.Bundle.mk stockPresetSandboxes.toList stockPresetApprovals.toList)

def fresh (selected : Option String) (fallback : String) : List Presets.Event :=
  let name := selected.getD fallback
  if stockPresetNames.contains name then Presets.pin stock false false ⟨"workspace-write","ask"⟩ name {} else []

theorem denied_edits_do_not_change_fresh_permissions (initial : Option String)
    (history : List Attempt) (fallback : String) :
    fresh (after initial history) fallback = fresh (after initial (history.filter admitted)) fallback := by
  suffices h : after initial history = after initial (history.filter admitted) by rw [h]
  induction history with
  | nil => rfl
  | cons a rest ih =>
    cases h : admitted a with
    | false => simpa [after,List.filter,h,effectiveWrite,accepts,cleared] using ih
    | true => simp [List.filter,h,after,ih]

theorem fresh_uses_selected_bundle (selected : Option String) (fallback : String) (b : Presets.Bundle)
    (known : stockPresetNames.contains (selected.getD fallback) = true)
    (found : Presets.resolve stock false (selected.getD fallback) = some b) :
    fresh selected fallback = [.preset (selected.getD fallback),.sandbox b.sandbox,.policy b.approval] := by
  unfold fresh
  simp only [known, ↓reduceIte]
  exact Presets.initial_bundle_from_config stock false false ⟨"workspace-write","ask"⟩ b _ found

/-- A new session selecting a different explicit default from its initial state
    can trace both permission knobs to an authorized committed settings request. -/
theorem fresh_changed_default_has_author (initial : Option String) (history : List Attempt)
    (name fallback : String) (bundle : Presets.Bundle) (changed : initial ≠ some name)
    (read : after initial history = some name) (known : stockPresetNames.contains name = true)
    (found : Presets.resolve stock false name = some bundle) :
    fresh (after initial history) fallback = [.preset name,.sandbox bundle.sandbox,.policy bundle.approval] ∧
    ∃ a ∈ history, canWrite a ∧ (a.expected = none ∨ a.expected = some a.actual) ∧
      a.published = true ∧ assignment a.input = some (some name) := by
  refine ⟨?_,(write_provenance initial history _ read).resolve_left changed⟩
  rw [read]
  exact fresh_uses_selected_bundle (some name) fallback bundle known found

/-- Events at the ConfigEditor storage and loader interfaces, after validating the candidate.
    Each boolean says that the corresponding awaited operation returned successfully. -/
inductive Phase where
  | write | activate | restore | reactivate
  deriving DecidableEq, Repr

structure EditorResult where
  calls : List Phase
  accepted : Bool
  deriving DecidableEq, Repr

def phaseOf : String → Option Phase
  | "write" => some .write
  | "activate" => some .activate
  | "restore" => some .restore
  | "reactivate" => some .reactivate
  | _ => none

def editor (w a r _l : Bool) : EditorResult :=
  ⟨(defaultEditorCalls w a r).toList.filterMap phaseOf,defaultEditorAccepted w a⟩

theorem editor_accepts_iff (w a r l : Bool) : (editor w a r l).accepted = true ↔ w = true ∧ a = true := by
  cases w <;> cases a <;> cases r <;> cases l <;> decide

theorem rollback_targets_prior_document (w a r l : Bool) :
    Phase.restore ∈ (editor w a r l).calls ↔ w = true ∧ a = false := by
  cases w <;> cases a <;> cases r <;> cases l <;> decide

theorem reload_prior_only_after_restore (w a r l : Bool) :
    Phase.reactivate ∈ (editor w a r l).calls ↔ w = true ∧ a = false ∧ r = true := by
  cases w <;> cases a <;> cases r <;> cases l <;> decide

/-- File-write arguments, projected to the defaultPreset field. Storage failures can happen
    after an interface call begins. Preserve attempted writes even when the caller gets an error. -/
def fileArguments (prior : Option String) (a : Attempt) (validated w live rollback reload : Bool) :=
  if cleared a && validated then (editor w live rollback reload).calls.filterMap fun phase =>
    match phase with
    | .write => some ((assignment a.input).getD prior)
    | .restore => some prior
    | _ => none
  else []

theorem each_file_write_authorized (prior value : Option String) (a : Attempt)
    (v w live rollback reload : Bool) (sent : value ∈ fileArguments prior a v w live rollback reload) :
    canWrite a ∧ (a.expected = none ∨ a.expected = some a.actual) ∧
      (value = (assignment a.input).getD prior ∨ value = prior) := by
  unfold fileArguments at sent
  split at sent
  next h =>
    have passed : accepts {a with published := true} = true := by
      change (cleared a && true) = true
      simpa using (Bool.and_eq_true_iff.mp h).1
    obtain ⟨auth,rev,_⟩ := (accepted_iff _).mp passed
    refine ⟨auth,rev,?_⟩
    obtain ⟨p,_,eq⟩ := List.mem_filterMap.mp sent
    cases p <;> simp_all
  next => simp at sent

theorem effective_after_editor (prior : Option String) (a : Attempt) (v w live rollback reload : Bool) :
    let result := editor w live rollback reload
    after prior [{a with published := v && result.accepted}] =
      if cleared a && v && w && live then (assignment a.input).getD prior else prior := by
  have accepted : (editor w live rollback reload).accepted = (w && live) := by
    cases w <;> cases live <;> cases rollback <;> cases reload <;> decide
  have same (p : Bool) : cleared {a with published := p} = cleared a := rfl
  simp only [after,effectiveWrite,accepts,same,accepted]
  cases cleared a <;> cases v <;> cases w <;> cases live <;> simp

end HarnessSecurity.DefaultPreset
