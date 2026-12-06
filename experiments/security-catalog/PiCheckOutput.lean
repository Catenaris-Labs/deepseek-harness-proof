import PiShare
import PiJSONWire
import «PiCheckOutputProgram.types»

namespace HarnessSecurity.PiCheckOutput

/-- Arguments after `auth check` on traces accepted by both option parsers. -/
structure Flags where
  disclose : Bool
  json : Bool
  refresh : Bool
  deriving Repr, DecidableEq

def flags (args : List String) : Flags :=
  ⟨args.any Pure.pcFlagCredentials, args.any Pure.pcFlagJson, !(args.any Pure.pcFlagNoRefresh)⟩

theorem explicit_flag (args : List String) : (flags args).disclose = true ↔ "--credentials" ∈ args := by
  simp [flags, Pure.pcFlagCredentials]

inductive Status where
  | ready (kind : String) | missingProvider | unconfigured | unavailable | invalid
  deriving Repr, DecidableEq

def Status.label : Status → String
  | .ready _ => "ready" | .invalid => "invalid" | _ => "not_ready"

def Status.detail : Status → String × String
  | .ready kind => ("authType",kind)
  | .missingProvider => ("reason","provider_not_found")
  | .unconfigured => ("reason","credentials_not_configured")
  | .unavailable => ("reason","credential_not_available")
  | .invalid => ("reason","invalid_state")

inductive Probe where
  | error | absent | configured (kind : String)
  deriving Repr, DecidableEq

/-- The first getAuth is tested only for presence when a refresh is allowed. -/
inductive Presence where
  | error | absent | present
  deriving Repr, DecidableEq

structure Checks where
  /-- Validated provider, otherwise the validated model name; used by the outer catch. -/
  requested : String
  /-- Runtime creation or model selection can throw before returning a provider. -/
  selected : Option String
  configError : Bool
  registered : Bool
  probe : Probe
  firstAuth : Presence
  deriving Repr, DecidableEq

def status (refresh : Bool) (c : Checks) : String × Status :=
  match c.selected with
  | none => (c.requested,.invalid)
  | some id => (id, if c.configError then .invalid else if !c.registered then .missingProvider
    else match c.probe with
      | .error => .invalid
      | .absent => .unconfigured
      | .configured kind =>
        if !refresh then .ready kind else match c.firstAuth with
          | .present => .ready kind | .absent => .unconfigured | .error => .invalid)

inductive Stored where
  | error | other | oauth (access : String)
inductive Resolution where
  | error | returned (auth : PiShare.Auth)

/-- The check and the explicit export use distinct observations of mutable credentials. -/
structure Material where
  stored : Stored
  resolved : Resolution

def readValue (refresh : Bool) (m : Material) : Except Unit (Option String) := do
  let fromAuth := fun () => match m.resolved with
    | .error => .error ()
    | .returned a => .ok (PiShare.credential a)
  match m.stored with
  | .error => throw ()
  | .other => fromAuth ()
  | .oauth key => if Pure.pcStored refresh "oauth" then return some key else fromAuth ()

theorem material_origin (refresh : Bool) (m : Material) (key : String) :
    readValue refresh m = .ok (some key) ↔
    (refresh = false ∧ m.stored = .oauth key) ∨
    ((m.stored = .other ∨ (refresh = true ∧ ∃ v, m.stored = .oauth v)) ∧
      ∃ a, m.resolved = .returned a ∧ PiShare.credential a = some key) := by
  obtain ⟨s,a⟩ := m
  cases s <;> cases a <;> cases refresh <;> simp [readValue, Pure.pcStored, Except.pure, pure, eq_comm]

structure Report where
  provider : String
  state : Status
  value : Option String
  deriving Repr, DecidableEq

def Report.exported (r : Report) : Option String := r.value.filter (!·.isEmpty)

def run (f : Flags) (c : Checks) (atProvider : String → Material) : Report :=
  let (id, s) := status f.refresh c
  if Pure.pcExport f.disclose s.label then
    match readValue f.refresh (atProvider id) with
    | .error _ => ⟨c.requested,.invalid,none⟩
    | .ok v => ⟨id, if (v.getD "").isEmpty then .unavailable else s, v⟩
  else ⟨id,s,none⟩

def stdout (json : Bool) (r : Report) : String :=
  let (k,v) := r.state.detail
  let members := [("status",r.state.label),("provider",r.provider),(k,v)] ++
    r.exported.toList.map fun value => ("credentials", value)
  Pure.pcLine (if json then PiJSONWire.objectText (members.map fun (n,s) => (n,PiJSONWire.quote s))
    else r.value.getD r.state.label)

def observed (f : Flags) (c : Checks) (secrets : String → Material) :=
  let r := run f c secrets
  ((stdout f.json r).toUTF8, Pure.pcExit r.state.label)

theorem release_iff (f : Flags) (c : Checks) (secrets : String → Material) (key : String) :
    (run f c secrets).exported = some key ↔
    f.disclose = true ∧ (status f.refresh c).2.label = "ready" ∧ key.isEmpty = false ∧
    readValue f.refresh (secrets (status f.refresh c).1) = .ok (some key) := by
  cases h : status f.refresh c with
  | mk id s =>
    cases gate : Pure.pcExport f.disclose s.label
    · have refused : ¬(f.disclose = true ∧ s.label = "ready") := by simpa [Pure.pcExport] using gate
      simp [run,h,gate,Report.exported]
      grind
    · have allowed : f.disclose = true ∧ s.label = "ready" := by simpa [Pure.pcExport] using gate
      cases read : readValue f.refresh (secrets id) with
      | error => simp [run,h,gate,read,Report.exported]
      | ok v =>
        cases v with
        | none => simp [run,h,gate,read,Report.exported]
        | some v =>
          cases empty : v.isEmpty <;> simp [run,h,read,Report.exported,allowed,Option.filter,empty] <;> grind

theorem exported_credential_source (args : List String) (c : Checks) (secrets : String → Material)
    (key : String) (emitted : (run (flags args) c secrets).exported = some key) :
    "--credentials" ∈ args ∧ ∃ id kind, status (flags args).refresh c = (id,.ready kind) ∧
    (("--no-refresh" ∈ args ∧ (secrets id).stored = .oauth key) ∨
      ((secrets id).stored = .other ∨ ((flags args).refresh = true ∧ ∃ v, (secrets id).stored = .oauth v)) ∧
      ∃ a, (secrets id).resolved = .returned a ∧ PiShare.credential a = some key) := by
  obtain ⟨flag,rdy,_,src⟩ := (release_iff ..).mp emitted
  refine ⟨(explicit_flag args).mp flag, ?_⟩
  cases h : status (flags args).refresh c with
  | mk id s =>
    rw [h] at rdy src
    cases s <;> simp [Status.label] at rdy
    case ready kind =>
      refine ⟨id,kind,rfl,?_⟩
      simpa [flags,Pure.pcFlagNoRefresh] using (material_origin ..).mp src

/-- The complete stdout bytes and process exit status depend on the public
    readiness decisions, even if changing a key changes the error text or
    the contents of a successfully resolved AuthResult. -/
theorem status_only (args : List String) (absent : "--credentials" ∉ args)
    (a b : Checks) (x y : String → Material)
    (sameStatus : status (flags args).refresh a = status (flags args).refresh b) :
    observed (flags args) a x = observed (flags args) b y := by
  have off : (flags args).disclose = false := by
    cases h : (flags args).disclose
    · rfl
    · exact False.elim (absent ((explicit_flag args).mp h))
  simp [observed,run,off,Pure.pcExport,sameStatus]

theorem unrelated_provider (f : Flags) (c : Checks) (x y : String → Material)
    (same : x (status f.refresh c).1 = y (status f.refresh c).1) :
    run f c x = run f c y := by
  cases h : status f.refresh c with
  | mk id s => simp [h] at same; simp [run,h,same]

/-- Own entries of the parsed auth.json object in enumeration order. API rows
    retain the source's two field-validation results. Non-string OAuth fields
    are absent. An absent expiry is not a number; false denotes nonfinite. -/
inductive Row where
  | invalid
  | api (keyOK envOK : Bool)
  | oauth (access refresh : Option String) (finiteExpiry : Option Bool)
  deriving Repr, DecidableEq

def validRow : Row → Bool
  | .invalid => false
  | .api key env => Pure.pcApiRow key env
  | .oauth a r e => Pure.pcOauthRow "oauth" a.isSome r.isSome e.isSome (e.getD false)

def accessField : Row → Option String
  | .oauth a _ _ => a
  | _ => none

/-- One successfully parsed object, no prior runtime override. A healthy,
    registered provider is selected directly. The storage instance caches
    the first validated object for both reads. none means the chosen slot
    takes the non-OAuth or absent path, outside this specialization. -/
def fileCheck (id : String) (withValue json hasOAuth : Bool) (rows : List (String × Row)) : Option Report :=
  let f : Flags := ⟨withValue,json,false⟩
  let base (p : Probe) : Checks := ⟨id,some id,false,true,p,.error⟩
  if !rows.all (fun p => validRow p.2) then
    some (run f (base .error) (fun _ => ⟨.error,.error⟩))
  else do
    let key ← (rows.lookup id).bind accessField
    let c := base (if hasOAuth then .configured "oauth" else .absent)
    return run f c (fun _ => ⟨.oauth key,.error⟩)

theorem validated_oauth_stdout (id key refresh : String) (rows : List (String × Row))
    (json : Bool) (valid : rows.all (fun p => validRow p.2) = true)
    (own : rows.lookup id = some (.oauth (some key) (some refresh) (some true))) :
    fileCheck id false json true rows = some ⟨id,.ready "oauth",none⟩ ∧
    fileCheck id true json true rows = some ⟨id,(if key.isEmpty then .unavailable else .ready "oauth"),some key⟩ := by
  simp [fileCheck,valid,own,accessField,run,status,Status.label,readValue,Pure.pcExport,Pure.pcStored]
  rfl

theorem readonly_key_substitution (id : String) (json : Bool) (rows other : List (String × Row))
    (left right refreshA refreshB : String)
    (validA : rows.all (fun p => validRow p.2) = true)
    (validB : other.all (fun p => validRow p.2) = true)
    (ownA : rows.lookup id = some (.oauth (some left) (some refreshA) (some true)))
    (ownB : other.lookup id = some (.oauth (some right) (some refreshB) (some true))) :
    let view := fun r : Report => ((stdout json r).toUTF8,Pure.pcExit r.state.label)
    (fileCheck id false json true rows).map view = (fileCheck id false json true other).map view := by
  rw [(validated_oauth_stdout id left refreshA rows json validA ownA).1,
      (validated_oauth_stdout id right refreshB other json validB ownB).1]

private theorem lookup_member (id : String) (r : Row) (rows : List (String × Row))
    (found : rows.lookup id = some r) : (id,r) ∈ rows := by
  induction rows with
  | nil => simp at found
  | cons pair rest ih =>
    obtain ⟨i,v⟩ := pair
    by_cases same : i = id
    · subst i
      simp [List.lookup] at found
      simp [found]
    · have miss : (id == i) = false := by simpa using Ne.symm same
      have tail : rest.lookup id = some r := by simpa [List.lookup,miss] using found
      exact List.mem_cons_of_mem _ (ih tail)

theorem file_release_source (id : String) (requested json supported : Bool) (rows : List (String × Row))
    (r : Report) (key : String) (closed : fileCheck id requested json supported rows = some r)
    (sent : r.exported = some key) :
    requested = true ∧ supported = true ∧ rows.all (fun p => validRow p.2) = true ∧
    ∃ refresh, rows.lookup id = some (.oauth (some key) (some refresh) (some true)) := by
  cases valid : rows.all (fun p => validRow p.2) with
  | false =>
    simp [fileCheck,valid,run,status,Status.label,Pure.pcExport] at closed
    subst r
    simp [Report.exported] at sent
  | true =>
    cases slot : rows.lookup id with
    | none => simp [fileCheck,valid,slot] at closed
    | some row =>
      have elem : (id,row) ∈ rows := lookup_member id row rows slot
      have ok := List.all_eq_true.mp valid _ elem
      cases row with
      | invalid | api => simp [fileCheck,valid,slot,accessField] at closed
      | oauth a b e =>
        cases a <;> cases b <;> cases e <;> simp [validRow,Pure.pcOauthRow] at ok
        rename_i a b value
        subst value
        cases requested <;> cases supported <;>
          simp [fileCheck,valid,slot,accessField,run,status,Status.label,Pure.pcExport,Pure.pcStored,readValue,Except.pure,pure] at closed <;>
          subst r <;> simp [Report.exported,Option.filter] at sent
        grind

end HarnessSecurity.PiCheckOutput
