import ResourceResolution

namespace HarnessSecurity.Presets
open Pure HarnessSecurity.Remote

structure Bundle where
  sandbox : String
  approval : String
  deriving DecidableEq, Repr

structure State where
  preset : Option String := none
  sandbox : Option String := none
  approval : Option String := none
  seeded : Bool := false
  deriving DecidableEq, Repr

inductive Event
  | preset (name : String)
  | sandbox (mode : String)
  | policy (value : String)
  | endSeed
  | unrelated
  deriving DecidableEq, Repr

def applyEvent (s : State) : Event → State
  | .preset n => {s with preset := some n}
  | .sandbox m => {s with sandbox := some m}
  | .policy p => {s with approval := some p}
  | .endSeed => {s with seeded := true}
  | .unrelated => s

theorem replay_keeps_only_permission_events (s : State) (log : List Event) :
    log.foldl applyEvent s = (log.filter (· != .unrelated)).foldl applyEvent s := by
  induction log generalizing s with
  | nil => rfl
  | cons e es ih => cases e <;> simp [applyEvent,ih]

def effective (defaults : Bundle) (s : State) : Bundle :=
  ⟨s.sandbox.getD defaults.sandbox,s.approval.getD defaults.approval⟩

/-- Catalog lookup also represents the live optional Auto registration. A
fresh value for the effective current name is obtained before building edits. -/
def changes (current target : String) (prior wanted : Bundle) : List Event :=
  (if presetNameChanged current target then [.preset target] else []) ++
  (if presetSandboxChanged wanted.sandbox prior.sandbox then [.sandbox wanted.sandbox] else []) ++
  (if presetApprovalChanged wanted.approval prior.approval then [.policy wanted.approval] else [])

theorem changes_exact_values (current target : String) (old new : Bundle) (e : Event) :
    e ∈ changes current target old new ↔
      (current ≠ target ∧ e = .preset target) ∨
      (new.sandbox ≠ old.sandbox ∧ e = .sandbox new.sandbox) ∨
      (new.approval ≠ old.approval ∧ e = .policy new.approval) := by
  by_cases n : current = target <;> by_cases m : new.sandbox = old.sandbox <;>
    by_cases a : new.approval = old.approval <;>
    simp_all [changes,presetNameChanged,presetSandboxChanged,presetApprovalChanged]

theorem successful_switch_installs_bundle (current target : String) (defaults new : Bundle) (s : State) :
    effective defaults ((changes current target (effective defaults s) new).foldl applyEvent s) = new := by
  rcases new with ⟨mode,answer⟩
  by_cases n : current = target <;> by_cases m : mode = s.sandbox.getD defaults.sandbox <;>
    by_cases a : answer = s.approval.getD defaults.approval <;>
    simp_all [changes,effective,presetNameChanged,presetSandboxChanged,presetApprovalChanged,applyEvent]

def autoBundle : Bundle := ⟨"danger-full-access","ask"⟩
def resolve (entries : List (String × Bundle)) (auto : Bool) (name : String) : Option Bundle :=
  (entries.lookup name).orElse (fun _ => if name = "auto" ∧ auto then some autoBundle else none)

def derive (entries : List (String × Bundle)) (auto : Bool) (defaults : Bundle) (s : State) :=
  let knobs := effective defaults s
  let saved := s.preset.bind fun name => do
    let spec ← resolve entries auto name
    if spec = knobs ∨ (name = "auto" ∧ spec.sandbox = knobs.sandbox ∧ knobs.approval = "never") then
      some name else none
  saved.getD (((entries.find? fun pair => pair.2 == knobs).map Prod.fst).getD "custom")

def pin (entries : List (String × Bundle)) (auto admit : Bool) (defaults : Bundle)
    (defaultName : String) (s : State) : List Event :=
  if s.preset = some "auto" ∧ !(auto && admit) then [] else
  if s.preset.isNone && s.sandbox.isNone && s.approval.isNone && !s.seeded then
    match resolve entries auto defaultName with
    | none => []
    | some spec => [.preset defaultName,.sandbox spec.sandbox,.policy spec.approval]
  else
    let name := derive entries auto defaults s
    (if s.preset.isNone && name != "custom" then [.preset name] else []) ++
    (if s.sandbox.isNone then [.sandbox defaults.sandbox] else []) ++
    (if s.approval.isNone then [.policy defaults.approval] else [])

theorem initial_bundle_from_config (entries : List (String × Bundle)) (auto admit : Bool)
    (defaults spec : Bundle) (name : String) (known : resolve entries auto name = some spec) :
    pin entries auto admit defaults name {} = [.preset name,.sandbox spec.sandbox,.policy spec.approval] := by
  simp [pin,known]

theorem restore_only_missing (entries : List (String × Bundle)) (auto admit : Bool)
    (defaults : Bundle) (name : String) (s : State) (e : Event)
    (wrote : e ∈ pin entries auto admit defaults name s) :
    match e with
    | .preset _ => s.preset = none
    | .sandbox _ => s.sandbox = none
    | .policy _ => s.approval = none
    | _ => False := by
  unfold pin at wrote
  split at wrote
  · simp at wrote
  · split at wrote
    next h =>
      cases hres : resolve entries auto name with
      | none => simp [hres] at wrote
      | some spec =>
        simp [hres] at wrote
        simp at h
        rcases wrote with rfl | rfl | rfl <;> tauto
    next =>
      generalize derive entries auto defaults s = current at wrote
      by_cases p : s.preset.isNone && current != "custom" <;> by_cases m : s.sandbox.isNone <;>
        by_cases a : s.approval.isNone <;> simp_all <;> aesop

def action := "permissionPresets/set"

/-- Resolve the session group from the same wire request whose sessionId is
passed to sessions.get. Other registered kinds may independently add resources. -/
def resources (sid : String) (before after : IdGroups) : IdGroups :=
  before ++ [("session",some [some sid])] ++ after

private def decodeId (k : String) (id : Option String) : Option Resource := do
    let s ← id
    if s.isEmpty then none else some (⟨k,some s⟩ : Resource)

private theorem collect_target (sid : String) (before after : IdGroups) (rs : List Resource)
    (ok : collectGroups (resources sid before after) = some rs) : session sid ∈ rs := by
  induction before generalizing rs with
  | nil =>
    simp only [resources,List.nil_append,List.singleton_append,collectGroups] at ok
    by_cases empty : sid.isEmpty <;> cases h : collectGroups after <;>
      simp_all [session]
    subst rs; simp
  | cons head tail ih =>
    rcases head with ⟨k,v⟩
    change (do let inputs ← v
               let xs ← inputs.mapM (decodeId k)
               let ys ← collectGroups (resources sid tail after)
               pure (xs ++ ys)) = some rs at ok
    cases v with
    | none => simp at ok
    | some vs =>
      cases h : vs.mapM (decodeId k) <;> cases t : collectGroups (resources sid tail after) <;>
        simp [h,t] at ok
      subst rs
      exact List.mem_append_right _ (ih _ t)

theorem ordinary_gate_covers_session (endpoint : String) (ordinary : endpoint ≠ "remoteAccess/follow")
    (sid : String) (before after : IdGroups) (available : Bool)
    (snap : Snapshot) (granted : gate false endpoint (resources sid before after) available snap = true) :
    available = true ∧ ∃ i, permittedAt snap endpoint i (session sid) := by
  obtain ⟨rs,hr,ha,all⟩ : ∃ rs, callResources (resources sid before after) = some rs ∧
      available = true ∧ ∀ i r, rs[i]? = some r → permittedAt snap endpoint i r := by
    simpa [gateway_iff,ordinary] using granted
  unfold callResources at hr
  cases hc : collectGroups (resources sid before after) with
  | none => simp [hc] at hr
  | some xs =>
    have mem := collect_target _ _ _ _ hc
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      simp [hc] at hr
      subst rs
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
      exact ⟨ha,i,all i _ hi⟩

theorem gate_covers_target (sid : String) (before after : IdGroups) (available : Bool)
    (snap : Snapshot) (granted : gate false action (resources sid before after) available snap = true) :
    available = true ∧ ∃ i, permittedAt snap action i (session sid) :=
  ordinary_gate_covers_session action (by decide) sid before after available snap granted

/-- n is the number of append calls which committed before a setter or
observer stopped execution. A failure can leave an authorized prefix. -/
def written (owner : Bool) (sid requested current : String) (before after : IdGroups)
    (policyAvailable : Bool) (snap : Snapshot) (live autoAdmitted : Bool)
    (catalog : String → Option Bundle) (old : Bundle) (n : Nat) : List (String × Event) :=
  if gate owner action (resources sid before after) policyAvailable snap && live &&
      (requested != "auto" || autoAdmitted) then
    match catalog requested with
    | none => []
    | some spec => ((changes current requested old spec).take n).map (sid,·)
  else []

theorem every_remote_change_authorized (owner live auto available : Bool)
    (sid target current : String) (before after : IdGroups) (snap : Snapshot)
    (catalog : String → Option Bundle) (old : Bundle) (n : Nat) (actual : String) (e : Event)
    (changed : (actual,e) ∈ written owner sid target current before after available snap live auto catalog old n) :
    actual = sid ∧ live = true ∧ (target = "auto" → auto = true) ∧
      (owner = true ∨ (available = true ∧ ∃ i, permittedAt snap action i (session sid))) ∧
      ∃ spec, catalog target = some spec ∧
        ((current ≠ target ∧ e = .preset target) ∨
         (spec.sandbox ≠ old.sandbox ∧ e = .sandbox spec.sandbox) ∨
         (spec.approval ≠ old.approval ∧ e = .policy spec.approval)) := by
  unfold written at changed
  split at changed <;> rename_i hg
  · cases h : catalog target with
    | none => simp [h] at changed
    | some spec =>
      simp only [h,List.mem_map,Prod.mk.injEq] at changed
      obtain ⟨event,mem,rfl,rfl⟩ := changed
      have gates := Bool.and_eq_true_iff.mp hg
      obtain ⟨pass,alive⟩ := Bool.and_eq_true_iff.mp gates.1
      refine ⟨rfl,alive,?_,?_,spec,rfl,(changes_exact_values _ _ _ _ _).mp (List.mem_of_mem_take mem)⟩
      · intro eq
        simpa [eq] using gates.2
      · cases owner with
        | false => exact Or.inr (gate_covers_target _ _ _ _ _ pass)
        | true => exact Or.inl rfl
  · simp at changed

/-- Two synchronous projection reads in apply: one for the name and one for
the two knobs. Keeping them distinct also admits stable reads as a special case. -/
structure Reads where
  forName : State
  forKnobs : State

structure Request where
  sid : String
  target : String

def switchLog (req : Request) (owner available auto admit : Bool)
    (before after : IdGroups) (policy : Request → Snapshot) (read : String → Option Reads)
    (entries : List (String × Bundle)) (defaults : Bundle) (n : Nat) : List (String × Event) :=
  match read req.sid with
  | none => []
  | some views =>
    written owner req.sid req.target (derive entries auto defaults views.forName)
      before after available (policy req) true admit (resolve entries auto)
      (effective defaults views.forKnobs) n

theorem switch_log_provenance (req : Request) (owner available auto admit : Bool)
    (before after : IdGroups) (policy : Request → Snapshot) (read : String → Option Reads)
    (entries : List (String × Bundle)) (defaults : Bundle) (n : Nat) (sid : String) (e : Event)
    (emitted : (sid,e) ∈ switchLog req owner available auto admit before after policy read entries defaults n) :
    sid = req.sid ∧ (req.target = "auto" → admit = true) ∧
      (owner = true ∨ (available = true ∧ ∃ i, permittedAt (policy req) action i (session req.sid))) ∧
      ∃ views spec, read req.sid = some views ∧ resolve entries auto req.target = some spec ∧
        ((derive entries auto defaults views.forName ≠ req.target ∧ e = .preset req.target) ∨
         (spec.sandbox ≠ (effective defaults views.forKnobs).sandbox ∧ e = .sandbox spec.sandbox) ∨
         (spec.approval ≠ (effective defaults views.forKnobs).approval ∧ e = .policy spec.approval)) := by
  cases h : read req.sid with
  | none => simp [switchLog,h] at emitted
  | some views =>
    simp only [switchLog,h] at emitted
    obtain ⟨same,_,admission,auth,spec,found,which⟩ := every_remote_change_authorized
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ emitted
    exact ⟨same,admission,auth,views,spec,rfl,found,which⟩

end HarnessSecurity.Presets
