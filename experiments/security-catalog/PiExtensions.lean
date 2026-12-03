import PiTrust
import «PiExtensionProgram.types»

namespace HarnessSecurity.PiExtensions
open Pure

/-- One attempted insertion in the package manager's extension accumulator. -/
structure Entry where
  path : String
  source : String
  scope : String
  origin : String
  enabled : Bool
  deriving DecidableEq, Repr

/-- Operations can differ: merge resolves with trim, loading instead normalizes
    Unicode spaces, and resource keys consult the filesystem. -/
structure Paths where
  merge : String → String
  key : String → String
  load : String → String
  loadKey : String → String
  canonical : String → String

def firstBy (key : α → String) (seen : List String) : List α → List α
  | [] => []
  | a :: rest =>
      if key a ∈ seen then firstBy key seen rest
      else a :: firstBy key (key a :: seen) rest

theorem first_by_has_input (key : α → String) (xs : List α) (seen : List String) :
    ∀ x ∈ firstBy key seen xs, x ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [firstBy]
  | cons a xs ih =>
    intro x h
    simp only [firstBy] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ x h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ x h)

def rank (e : Entry) := piExtensionRank e.source e.scope e.origin

def catalog (p : Paths) (rows : List Entry) : List Entry :=
  let raw := firstBy Entry.path [] (rows.filter (fun e => !e.path.isEmpty))
  firstBy (fun e => p.key e.path) [] (raw.mergeSort (fun a b => decide (rank a ≤ rank b)))

theorem catalog_has_input (p : Paths) (rows : List Entry) (e : Entry)
    (h : e ∈ catalog p rows) : e ∈ rows := by
  have hs := first_by_has_input _ _ _ e h
  rw [List.mem_mergeSort] at hs
  exact (List.mem_filter.mp (first_by_has_input _ _ _ e hs)).1

def builtin (path : String) := path.startsWith piBuiltinPrefix

/-- Default loader options, without extra CLI extension paths. -/
def selection (p : Paths) (pre : Bool) (disabled : List String) (rows : List Entry) : List String :=
  let candidates := ((catalog p rows).filter Entry.enabled).map (fun e => p.merge e.path)
  (firstBy p.key [] candidates).filter (fun s => !builtin s ||
    (!pre && !(disabled.contains ((s.drop piBuiltinPrefix.length).toString))))

def remaining (p : Paths) (ok failed : List String) (selected : List String) : List String :=
  selected.filter (fun s => piNewExtension (ok.contains (p.loadKey s)) (failed.contains (p.loadKey s)))

def fileAttempts (p : Paths) (pre : Bool) (disabled ok failed : List String) (rows : List Entry) : List String :=
  ((remaining p ok failed (selection p pre disabled rows)).filter (fun s => !builtin s)).map p.load

theorem selection_has_enabled_source (p : Paths) (pre : Bool) (disabled : List String)
    (rows : List Entry) (s : String) (h : s ∈ selection p pre disabled rows) :
    ∃ e ∈ rows, e.enabled = true ∧ p.merge e.path = s := by
  have hi := first_by_has_input _ _ _ s (List.mem_filter.mp h).1
  obtain ⟨e, he, eq⟩ := List.mem_map.mp hi
  obtain ⟨member, enabled⟩ := List.mem_filter.mp he
  exact ⟨e, catalog_has_input p rows e member, enabled, eq⟩

theorem file_attempt_provenance (p : Paths) (pre : Bool) (disabled ok failed : List String)
    (rows : List Entry) (file : String) (h : file ∈ fileAttempts p pre disabled ok failed rows) :
    ∃ e ∈ rows, e.enabled = true ∧ builtin (p.merge e.path) = false ∧
      p.loadKey (p.merge e.path) ∉ ok ∧ p.loadKey (p.merge e.path) ∉ failed ∧
      p.load (p.merge e.path) = file := by
  obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
  obtain ⟨hr, external⟩ := List.mem_filter.mp hs
  obtain ⟨selected, fresh⟩ := List.mem_filter.mp hr
  obtain ⟨e, member, enabled, rfl⟩ := selection_has_enabled_source p pre disabled rows s selected
  have hf : p.loadKey (p.merge e.path) ∉ ok ∧ p.loadKey (p.merge e.path) ∉ failed := by
    simpa [piNewExtension] using fresh
  exact ⟨e, member, enabled, by simpa using external, hf.1, hf.2, eq⟩

/-- Source streams for default automatic discovery with no configured package
    or explicit path entries. Builtin entries follow the filesystem resources. -/
def automatic (trusted : Bool) (project user builtins : List Entry) :=
  (if (piProjectAutoKinds trusted).contains "extensions" then project else []) ++ user ++ builtins

theorem closed_automatic (project user builtins : List Entry) :
    automatic false project user builtins = user ++ builtins := by
  simp [automatic, piProjectAutoKinds]

theorem denied_discovery_independent (p : Paths) (pre : Bool) (disabled ok failed : List String)
    (a b user builtins : List Entry) :
    fileAttempts p pre disabled ok failed (automatic false a user builtins) =
    fileAttempts p pre disabled ok failed (automatic false b user builtins) := by simp [closed_automatic]

theorem denied_phase_file_has_public_source (p : Paths) (pre : Bool) (disabled ok failed : List String)
    (project user builtins : List Entry) (file : String)
    (h : file ∈ fileAttempts p pre disabled ok failed (automatic false project user builtins)) :
    ∃ e ∈ user ++ builtins, e.enabled = true ∧ p.load (p.merge e.path) = file := by
  obtain ⟨e, mem, enabled, _, _, _, eq⟩ := file_attempt_provenance _ _ _ _ _ _ _ h
  exact ⟨e, by simpa [closed_automatic] using mem, enabled, eq⟩

/-- Default global settings. Package/local expansion for a trusted project
    supplies ordered insertions. The project's override patterns may also
    change which builtin candidates are enabled. -/
structure ProjectConfig where
  packages : List Entry
  localFiles : List Entry
  autoFiles : List Entry
  builtinOverrides : List Entry

def inputs (trusted : Bool) (cfg : ProjectConfig) (user builtins : List Entry) :=
  (if trusted then cfg.packages ++ cfg.localFiles else []) ++
    automatic trusted cfg.autoFiles user (if trusted then cfg.builtinOverrides else builtins)

theorem denied_settings_and_discovery (cfg : ProjectConfig) (user builtins : List Entry) :
    inputs false cfg user builtins = user ++ builtins := by simp [inputs, closed_automatic]

/-- Registered builtin factories receive their synthetic path. Unknown names
    only add a diagnostic. The registry value identifies the factory. -/
def builtinCalls (registry : String → Option α) (paths : List String) : List (String × α) :=
  (paths.filter builtin).filterMap (fun s => (registry ((s.drop piBuiltinPrefix.length).toString)).map (s, ·))

theorem builtin_call_has_registered_factory (p : Paths) (pre : Bool) (disabled ok failed : List String)
    (rows : List Entry) (registry : String → Option α) (s : String) (f : α)
    (h : (s,f) ∈ builtinCalls registry (remaining p ok failed (selection p pre disabled rows))) :
    registry ((s.drop piBuiltinPrefix.length).toString) = some f ∧
    ((s.drop piBuiltinPrefix.length).toString) ∉ disabled ∧ pre = false ∧
    ∃ e ∈ rows, e.enabled = true ∧ p.merge e.path = s := by
  obtain ⟨k, hk, pair⟩ := List.mem_filterMap.mp h
  obtain ⟨v, hv, idPair⟩ := Option.map_eq_some_iff.mp pair
  cases idPair
  obtain ⟨kept, isBuiltin⟩ := List.mem_filter.mp hk
  have selected := (List.mem_filter.mp kept).1
  have pass := (List.mem_filter.mp selected).2
  simp [isBuiltin] at pass
  exact ⟨hv, pass.2, pass.1, selection_has_enabled_source _ _ _ _ _ selected⟩

/-- Sequential cached calls at one current token. An imported function enters
    the cache before initialization and can survive a factory exception. -/
def runImports (canonical : String → String) (valid : String → Bool)
    (cached : List String) : List String → List String × List String
  | [] => ([], cached)
  | path :: rest =>
    if path ∈ cached then runImports canonical valid cached rest
    else
      let next := runImports canonical valid (if valid path then path :: cached else cached) rest
      (canonical path :: next.1, next.2)

theorem each_import_has_requested_path (canonical : String → String) (valid : String → Bool)
    (files cached : List String) : ∀ imp ∈ (runImports canonical valid cached files).1,
    ∃ file ∈ files, canonical file = imp := by
  induction files generalizing cached with
  | nil => simp [runImports]
  | cons f fs ih =>
    intro imp h
    simp only [runImports] at h
    split at h
    · obtain ⟨g, mem, eq⟩ := ih _ _ h
      exact ⟨g, List.mem_cons_of_mem _ mem, eq⟩
    · rcases List.mem_cons.mp h with eq | tail
      · exact ⟨f, List.mem_cons_self, eq.symm⟩
      · obtain ⟨g, mem, eq⟩ := ih _ _ tail
        exact ⟨g, List.mem_cons_of_mem _ mem, eq⟩

/-- Current-token tests are separately sampled before and after the async
    import. Tags identify factory objects; an absent import denotes failure. -/
structure ModuleResult (α : Type) where
  imported : Option String
  factory : Option α
  write : Option (String × α)
  deriving Repr

def moduleResult (canonical : String → String) (path : String) (hitCurrent putCurrent : Bool)
    (lookup : String → Option α) (imported : Option α) : ModuleResult α :=
  match (if hitCurrent then lookup path else none) with
  | some f => ⟨none, some f, none⟩
  | none => ⟨some (canonical path), imported, if putCurrent then imported.map (path, ·) else none⟩

theorem imported_path_provenance (p : Paths) (pre : Bool) (disabled ok failed : List String)
    (rows : List Entry) (file imp : String) (before after : Bool) (lookup : String → Option α)
    (value : Option α) (h : file ∈ fileAttempts p pre disabled ok failed rows)
    (called : (moduleResult p.canonical file before after lookup value).imported = some imp) :
    ∃ e ∈ rows, e.enabled = true ∧ p.canonical (p.load (p.merge e.path)) = imp := by
  obtain ⟨e, mem, enabled, _, _, _, eq⟩ := file_attempt_provenance _ _ _ _ _ _ _ h
  unfold moduleResult at called
  split at called
  · cases called
  · exact ⟨e, mem, enabled, by rw [eq]; exact Option.some.inj called⟩

theorem expired_generation_cannot_publish (canonical : String → String) (path : String) (before present dir : Bool)
    (lookup : String → Option α) (value : Option α) :
    (moduleResult canonical path before (piCurrentExtensionToken present dir false) lookup value).write = none := by
  unfold moduleResult
  split <;> simp [piCurrentExtensionToken]

theorem cache_hit_returns_same_factory (canonical : String → String) (path : String) (after : Bool)
    (lookup : String → Option α) (f : α) (value : Option α) (h : lookup path = some f) :
    (moduleResult canonical path true after lookup value).factory = some f ∧
    (moduleResult canonical path true after lookup value).imported = none := by simp [moduleResult,h]

/-- A first-level import that no public candidate could supply must have
    occurred in a trusted phase of this stock automatic-discovery launch. -/
theorem project_only_import_requires_authority (p : Paths) (project user builtins : List Entry)
    (stored : Option Bool) (ui selected positive phase pre : Bool) (disabled ok failed : List String)
    (file imp : String) (before after : Bool) (lookup : String → Option α) (value : Option α)
    (atPhase : phase ∈ PiTrust.phases none stored true true ui selected positive)
    (attempt : file ∈ fileAttempts p pre disabled ok failed (automatic phase project user builtins))
    (called : (moduleResult p.canonical file before after lookup value).imported = some imp)
    (exclusive : ∀ e ∈ user ++ builtins, e.enabled = true → p.canonical (p.load (p.merge e.path)) ≠ imp) :
    stored = some true ∨ (stored = none ∧ ui = true ∧ selected = true ∧ positive = true) := by
  cases phase with
  | true => exact (PiTrust.protected_project_discovery_requires_authority ..).1 atPhase
  | false =>
    obtain ⟨e, h, enabled, eq⟩ := imported_path_provenance _ _ _ _ _ _ _ _ _ _ _ _ attempt called
    exact (exclusive e (by simpa [closed_automatic] using h) enabled eq).elim

/-- Every fresh first-level import during a protected default launch has a
    public source or a trusted phase. Quantification includes arbitrary ordered
    output of project package expansion and arbitrary previously cached files. -/
theorem launch_import_authority (p : Paths) (cfg : ProjectConfig) (user builtins : List Entry)
    (stored : Option Bool) (ui selected positive phase pre : Bool) (disabled ok failed cached : List String)
    (valid : String → Bool) (imp : String)
    (atPhase : phase ∈ PiTrust.phases none stored true true ui selected positive)
    (called : imp ∈ (runImports p.canonical valid cached
      (fileAttempts p pre disabled ok failed (inputs phase cfg user builtins))).1) :
    (∃ e ∈ user ++ builtins, e.enabled = true ∧ p.canonical (p.load (p.merge e.path)) = imp) ∨
      stored = some true ∨ (stored = none ∧ ui = true ∧ selected = true ∧ positive = true) := by
  cases phase with
  | true => exact Or.inr ((PiTrust.protected_project_discovery_requires_authority ..).1 atPhase)
  | false =>
    obtain ⟨file, attempted, pathEq⟩ := each_import_has_requested_path _ _ _ _ _ called
    obtain ⟨e, mem, enabled, _, _, _, eq⟩ := file_attempt_provenance _ _ _ _ _ _ _ attempted
    exact Or.inl ⟨e, by simpa [denied_settings_and_discovery] using mem, enabled, by rw [eq, pathEq]⟩

end HarnessSecurity.PiExtensions
