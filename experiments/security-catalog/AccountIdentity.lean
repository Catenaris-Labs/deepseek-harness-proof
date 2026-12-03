import AccountRoute
import «AccountIdentityProgram.types»

namespace HarnessSecurity.AccountIdentity
open Pure AccountRoute

/-- The credential store may reject the read before the reader examines cancellation.
    Fields are decoded field types, including the URL parser's validated issuer. -/
inductive Slot | failed | absent | entry (fields : Fields)
structure Timing where
  closed : Bool
  atRead : Bool
  atSession : Bool

def schemaOK (f : Fields) : Bool :=
  f.version == some acGrantVersion && !(f.token.getD "").isEmpty && f.issuer.isSome

def reader (t : Timing) : Slot → String
  | .absent => aiRead t.closed false true t.atRead "" false "" platform
  | .failed => aiRead t.closed true false t.atRead "" false "" platform
  | .entry f => aiRead t.closed false false t.atRead f.kind (schemaOK f) (f.issuer.getD "") platform

def sessionStatus (t : Timing) (s : Slot) := aiSession (reader t s) t.atSession

def cachedId (cache : Option (String × String)) (token : String) : String :=
  match cache with
  | none => aiCachedId false "" token ""
  | some (key,id) => aiCachedId true key token id

structure Snapshot where
  origin : String
  token : String
  userId : Option String
  requestHeaders : List (String × String)
  deriving DecidableEq, Repr

def nonempty (v : String) : Option String := if v.isEmpty then none else some v

/-- Default local deployment: empty embeddedPageDist and empty accountRequestHeaders. -/
def snapshot (t : Timing) (s : Slot) (cache : Option (String × String)) : Option Snapshot :=
  match s with
  | .entry f => if sessionStatus t s = "grant" then
      let token := f.token.getD ""
      some ⟨platform,token,nonempty (cachedId cache token),[]⟩ else none
  | _ => none

theorem reader_accepts (t : Timing) (f : Fields) :
    reader t (.entry f) = "grant" ↔ t.closed = false ∧ t.atRead = false ∧ f.kind = "grant" ∧
      f.version = some 1 ∧ (f.token.getD "").isEmpty = false ∧ f.issuer = some platform := by
  cases t with | mk c a l =>
    cases c <;> cases a <;> cases h : f.issuer <;>
      simp [reader,aiRead,schemaOK,h,acGrantVersion]
    all_goals grind

theorem session_accepts (t : Timing) (s : Slot) :
    sessionStatus t s = "grant" ↔ reader t s = "grant" ∧ t.atSession = false := by
  simp [sessionStatus,aiSession]; grind

theorem snapshot_authority (t : Timing) (s : Slot) (cache : Option (String × String)) (v : Snapshot)
    (ok : snapshot t s cache = some v) :
    t.closed = false ∧ t.atRead = false ∧ t.atSession = false ∧ v.origin = platform ∧
      v.requestHeaders = [] ∧ ∃ f, s = .entry f ∧ selectGrant (stored f) = some ⟨platform,v.token⟩ := by
  cases s with
  | failed | absent => simp [snapshot] at ok
  | entry f =>
    simp only [snapshot] at ok
    split at ok
    next h =>
      obtain ⟨read,last⟩ := (session_accepts ..).mp h
      obtain ⟨active,live,kind,ver,tok,issuer⟩ := (reader_accepts ..).mp read
      cases ok
      refine ⟨active,live,last,rfl,rfl,f,rfl,(fields_iff ..).mpr ⟨kind,ver,?_,tok,issuer,rfl⟩⟩
      cases e : f.token <;> simp_all
    next => contradiction

theorem cached_identity (cache : Option (String × String)) (token id : String) :
    nonempty (cachedId cache token) = some id ↔ cache = some (token,id) ∧ id.isEmpty = false := by
  cases cache with
  | none => simp [cachedId,aiCachedId,nonempty]
  | some p => rcases p with ⟨k,v⟩; simp [cachedId,aiCachedId,nonempty]; grind

/-- id is returned by the actual UUID schema. A missing record, a wrong kind or
    failed validation contributes none. The OS string is a runtime input. -/
structure Identity where
  deviceId : Option String
  userId : Option String
  osVersion : String
  deriving DecidableEq, Repr

def identity (deviceId : Option String) (session : Option Snapshot) (os : String) : Identity :=
  ⟨deviceId,session.bind Snapshot.userId,os⟩

def identityKeys (t : Timing) := [aiDeviceKey] ++ (if t.closed then [] else [aiGrantKey])

theorem identity_read_scope (t : Timing) :
    identityKeys t = (if t.closed then ["deepseek-account-platform/device"] else
      ["deepseek-account-platform/device","deepseek-account-platform/default"]) := by
  cases t with | mk c a s => cases c <;> rfl

theorem identity_user_evidence (t : Timing) (s : Slot) (cache : Option (String × String))
    (device : Option String) (os id : String)
    (shown : (identity device (snapshot t s cache) os).userId = some id) :
    ∃ v, snapshot t s cache = some v ∧ cache = some (v.token,id) ∧ id.isEmpty = false := by
  cases s with
  | failed | absent => simp [snapshot,identity] at shown
  | entry f =>
    by_cases h : sessionStatus t (.entry f) = "grant"
    · simp [identity,snapshot,h] at shown
      exact ⟨⟨platform,f.token.getD "",nonempty (cachedId cache (f.token.getD "")),[]⟩,by simp only [snapshot,h,ite_true],
        (cached_identity ..).mp shown⟩
    · simp [identity,snapshot,h] at shown

theorem identity_public_projection (left right : Option Snapshot) (d : Option String) (os : String)
    (sameId : left.bind Snapshot.userId = right.bind Snapshot.userId) :
    identity d left os = identity d right os := by simp [identity,sameId]

/-- Parallel store reads can both reject. The ordering is observed from the runtime. -/
def identityError (status : String) (deviceFailed deviceRejectedFirst : Bool) : String :=
  if deviceFailed && (deviceRejectedFirst || status == "grant" || status == "null") then "device-error"
  else if status = "grant" || status = "null" then "" else status

def deviceProjection (kind : String) (validated : Option String) : Option String :=
  nonempty (aiDeviceId kind validated.isSome (validated.getD ""))

theorem device_field_source (kind : String) (validated : Option String) (id : String) :
    deviceProjection kind validated = some id ↔
      kind = "grant" ∧ validated = some id ∧ id.isEmpty = false := by
  cases validated <;> simp [deviceProjection,aiDeviceId,nonempty]
  all_goals grind

def retag (rename : String → String) (cache : Option (String × String)) :=
  cache.map fun (key,id) => (rename key,id)

theorem identity_credential_substitution (rename : String → String)
    (injective : Function.Injective rename) (token : String) (validity : (rename token).isEmpty = token.isEmpty)
    (t : Timing) (f : Fields) (cache : Option (String × String)) (d : Option String) (os : String) :
    let before := Slot.entry {f with token := some token}
    let after := Slot.entry {f with token := some (rename token)}
    sessionStatus t before = sessionStatus t after ∧
      identity d (snapshot t before cache) os = identity d (snapshot t after (retag rename cache)) os := by
  have status : sessionStatus t (.entry {f with token := some token}) =
      sessionStatus t (.entry {f with token := some (rename token)}) := by
    simp [sessionStatus,reader,schemaOK,validity]
  have ids : cachedId (retag rename cache) (rename token) = cachedId cache token := by
    cases cache with
    | none => rfl
    | some p => rcases p with ⟨k,v⟩; simp [cachedId,retag,aiCachedId,injective.eq_iff]
  refine ⟨status,?_⟩
  simp only [snapshot,status,Option.getD_some]
  split <;> simp [identity,ids]

inductive Update | invalidate | profile (status token id : String)
  deriving DecidableEq, Repr

/-- Newest event first. Invalidation clears the cache; a nonready profile leaves it intact. -/
def history : List Update → Option (String × String)
  | [] | .invalidate :: _ => none
  | .profile status token id :: prev =>
    if aiSkipUpdate status then history prev else some (token,id)

def skipped : Update → Bool
  | .invalidate => false
  | .profile status _ _ => aiSkipUpdate status

theorem history_origin (events : List Update) (token id : String)
    (saved : history events = some (token,id)) :
    ∃ newer older, events = newer ++ .profile "ready" token id :: older ∧
      ∀ e ∈ newer, skipped e = true := by
  induction events with
  | nil => simp [history] at saved
  | cons e prev ih =>
    cases e with
    | invalidate => simp [history] at saved
    | profile status key uid =>
      by_cases h : status = "ready"
      · subst status
        simp [history,aiSkipUpdate] at saved
        obtain ⟨rfl,rfl⟩ := saved
        exact ⟨[],prev,rfl,by simp⟩
      · obtain ⟨newer,older,hist,allSkipped⟩ := ih (by simpa [history,aiSkipUpdate,h] using saved)
        refine ⟨.profile status key uid :: newer,older,by simp [hist],?_⟩
        intro x mem
        rcases List.mem_cons.mp mem with rfl | rest
        · simp [skipped,aiSkipUpdate,h]
        · exact allSkipped x rest

theorem disclosed_user_history (events : List Update) (t : Timing) (s : Slot)
    (device : Option String) (os id : String)
    (seen : (identity device (snapshot t s (history events)) os).userId = some id) :
    ∃ f token newer older, s = .entry f ∧ selectGrant (stored f) = some ⟨platform,token⟩ ∧
      events = newer ++ .profile "ready" token id :: older ∧ ∀ e ∈ newer, skipped e = true := by
  obtain ⟨v,snap,hit,_⟩ := identity_user_evidence _ _ _ _ _ _ seen
  obtain ⟨_,_,_,_,_,f,entry,grant⟩ := snapshot_authority _ _ _ _ snap
  obtain ⟨newer,older,eq,skip⟩ := history_origin _ _ _ hit
  exact ⟨f,v.token,newer,older,entry,grant,eq,skip⟩

/-- A projection of the device store reply. A rejected store read is distinct
    from a successful read whose UUID was absent or rejected by the schema. -/
inductive DeviceRead | failed | returned (kind : String) (validated : Option String)
  deriving DecidableEq, Repr

def DeviceRead.id : DeviceRead → Option String
  | .failed => none
  | .returned kind validated => deviceProjection kind validated

def getIdentity (t : Timing) (s : Slot) (cache : Option (String × String))
    (d : DeviceRead) (deviceRejectedFirst : Bool) (os : String) : Except String Identity :=
  let err := identityError (sessionStatus t s) (d == .failed) deviceRejectedFirst
  if err = "" then .ok (identity d.id (snapshot t s cache) os) else .error err

theorem result_substitution (rename : String → String) (inj : Function.Injective rename)
    (token : String) (validity : (rename token).isEmpty = token.isEmpty)
    (t : Timing) (f : Fields) (cache : Option (String × String)) (d : DeviceRead) (order : Bool) (os : String) :
    getIdentity t (.entry {f with token := some token}) cache d order os =
    getIdentity t (.entry {f with token := some (rename token)}) (retag rename cache) d order os := by
  obtain ⟨status,view⟩ := identity_credential_substitution rename inj token validity t f cache d.id os
  simp only [getIdentity,status,view]

theorem result_sources (events : List Update) (t : Timing) (s : Slot) (d : DeviceRead) (order : Bool)
    (os : String) (v : Identity) (ok : getIdentity t s (history events) d order os = .ok v) :
    v.osVersion = os ∧
    (∀ id, v.deviceId = some id → ∃ validated, d = .returned "grant" validated ∧ validated = some id) ∧
    (∀ id, v.userId = some id → ∃ f token newer older,
      s = .entry f ∧ selectGrant (stored f) = some ⟨platform,token⟩ ∧
      events = newer ++ .profile "ready" token id :: older ∧ ∀ e ∈ newer, skipped e = true) := by
  simp only [getIdentity] at ok
  split at ok
  next =>
    cases ok
    refine ⟨rfl,?_,fun id seen => disclosed_user_history events t s d.id os id seen⟩
    intro id hit
    cases d with
    | failed => simp [identity,DeviceRead.id] at hit
    | returned kind checked =>
      obtain ⟨rfl,value,_⟩ := (device_field_source kind checked id).mp hit
      exact ⟨checked,rfl,value⟩
  next => contradiction

theorem desktop_telemetry_gates (profile : String) :
    (aiSkipAnalytics profile = true ↔ profile ≠ "desktop") ∧
    (aiSkipExporter profile = true ↔ profile ≠ "desktop") := by
  simp [aiSkipAnalytics,aiSkipExporter]

theorem web_telemetry_disabled : aiSkipAnalytics "web" = true ∧ aiSkipExporter "web" = true := by decide

end HarnessSecurity.AccountIdentity
