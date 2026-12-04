import FileWatch
import GatewayApply
import Presets

namespace HarnessSecurity.WatchScope
open Pure

structure Scope where
  sid : String
  root : String
  deriving DecidableEq, Repr

/-- A stored header carries an opaque identity for the projection cache. -/
structure Header where
  ref : Nat
  cwd : Option String

/-- Outer none denotes a failed operation; inner none denotes missing data.
    The wire lookup does not pass the stream cancellation signal to stat. -/
structure Store where
  live : String → Option (Option Nat)
  policyRoot : Nat → Option String
  header : String → Option (Option Header)
  cached : Header → Option (Option String)
  fallback : Option String

def storedRoot (s : Store) (h : Header) : Option String := do
  let cached ← s.cached h
  cached.orElse fun _ => h.cwd.orElse fun _ => s.fallback

def scopeOf (s : Store) (sid : String) : Option Scope := do
  let live ← s.live sid
  let root ← match live with
    | some ref => s.policyRoot ref
    | none => do
      let header ← (s.header sid).join
      storedRoot s header
  return ⟨sid, root⟩

theorem scope_iff (s : Store) (sid : String) (q : Scope) :
    scopeOf s sid = some q ↔ q.sid = sid ∧
      ((∃ ref, s.live sid = some (some ref) ∧ s.policyRoot ref = some q.root) ∨
       (s.live sid = some none ∧ ∃ h, s.header sid = some (some h) ∧ storedRoot s h = some q.root)) := by
  cases q with
  | mk id root =>
    cases hl : s.live sid with
    | none => simp [scopeOf,hl]
    | some l =>
      cases l with
      | some ref => simp [scopeOf,hl,Option.bind_eq_some_iff]; grind
      | none =>
        cases hh : s.header sid with
        | none => simp [scopeOf,hl,hh]
        | some h =>
          cases h <;> simp [scopeOf,hl,hh,Option.bind_eq_some_iff]
          grind

theorem stored_priority (s : Store) (h : Header) (root : String) :
    storedRoot s h = some root ↔ s.cached h = some (some root) ∨
      (s.cached h = some none ∧ (h.cwd = some root ∨ (h.cwd = none ∧ s.fallback = some root))) := by
  cases hc : s.cached h with
  | none => simp [storedRoot,hc]
  | some c => cases c <;> cases hd : h.cwd <;> simp [storedRoot,hc,hd]

/-- Separate canonical identity (used by the watch) from the session-relative
    path argument. All asynchronous results are sampled at their own call. -/
structure Backend where
  resolveRoot : String → Option String
  resolvePath : String → String → Option String
  stat : String → Option (Option String)
  inside : String → String → Bool
  installed : String → Bool

/-- Observations at the source's setup checkpoints. afterRoot also accounts
    for an already closed follower; installed includes synchronous listener failure. -/
structure Stops where
  beforeRoot : Bool
  afterRoot : Bool
  afterTarget : Bool
  afterStat : Bool
  afterWatch : Bool

structure Ready where
  scope : Scope
  rootKey : String
  targetKey : String
  deriving DecidableEq, Repr

def start (s : Store) (b : Backend) (stops : Stops) (sid path : String) : Option Ready := do
  let q ← scopeOf s sid
  guard (!stops.beforeRoot)
  let r ← b.resolveRoot q.root
  guard (!stops.afterRoot)
  let t ← b.resolvePath q.root path
  guard (!stops.afterTarget)
  let kind ← b.stat t
  guard (!watchForbidden (kind.getD "") (b.inside r t) && !stops.afterStat)
  guard (b.installed t && !stops.afterWatch)
  return ⟨q,r,t⟩

theorem ready_iff (s : Store) (b : Backend) (c : Stops) (sid path : String) (v : Ready) :
    start s b c sid path = some v ↔
      scopeOf s sid = some v.scope ∧ c.beforeRoot = false ∧ b.resolveRoot v.scope.root = some v.rootKey ∧
      c.afterRoot = false ∧ b.resolvePath v.scope.root path = some v.targetKey ∧ c.afterTarget = false ∧
      (∃ kind, b.stat v.targetKey = some kind ∧ (kind = some "directory" → b.inside v.rootKey v.targetKey = true)) ∧
      c.afterStat = false ∧ b.installed v.targetKey = true ∧ c.afterWatch = false := by
  cases v with
  | mk q r t =>
    simp [start,Option.bind_eq_some_iff,guard,watchForbidden]
    intro _ _ _ _ _ _
    cases b.stat t with
    | none => simp
    | some kind =>
      cases kind <;> simp
      grind

def action := "workspaceFiles/changes"

def resourcePlan (defaults : List (String × Resolution.DefaultSource))
    (readers : List (String × Resolution.ReadResult)) : Resolution.Plan :=
  ⟨defaults,none,[⟨"workspaceFileScopeId",some "session"⟩,⟨"path",none⟩],readers⟩

theorem session_resource (defs readers) (args : Resolution.Args) (sid : String)
    (wire : args "workspaceFileScopeId" = some (.str sid))
    (unmodified : (Resolution.readerSources (resourcePlan defs readers)).reverse.lookup "session" = none) :
    (Resolution.selectedSources (resourcePlan defs readers) args).lookup "session" =
      some (some [some sid]) := by
  rw [Resolution.source_precedence,unmodified]
  simp [Resolution.lookupSources,resourcePlan,wire]
  exact Or.inl rfl

theorem session_group_parts (gs : Remote.IdGroups) (sid : String)
    (found : gs.lookup "session" = some (some [some sid])) :
    ∃ before after, gs = Presets.resources sid before after := by
  induction gs with
  | nil => simp at found
  | cons g rest ih =>
    obtain ⟨kind,ids⟩ := g
    by_cases same : "session" = kind
    · subst kind
      have eq : ids = some [some sid] := by simpa [List.lookup] using found
      exact ⟨[],rest,by simp [Presets.resources,eq]⟩
    · have tail : rest.lookup "session" = some (some [some sid]) := by
        simpa [List.lookup,same,beq_false_of_ne same] using found
      obtain ⟨pre,post,eq⟩ := ih tail
      exact ⟨(kind,ids)::pre,post,by simp [Presets.resources] at eq ⊢; rw [eq]⟩

/-- Specialize the common gateway to a registered descriptor whose resource
    plan includes the wire lookup's session group. The descriptor and the
    resource-plan correspondence are explicit hypotheses. -/
theorem gateway_session (reg : DescriptorRegistry.State GatewayApply.Definition)
    (src : String → Option GatewayApply.Definition) (t : HttpRouting.Tables) (x : HttpRouting.Access)
    (r : GatewayApply.Request) (h : GatewayApply.Host) (p : GatewayApply.Prepared)
    (d : GatewayApply.Definition) (v : HttpRouting.Entries) (sid : String) (defaults readers)
    (resolved : DescriptorRegistry.resolve reg src r.endpoint = some d)
    (validated : HttpRouting.validate d.schema r.raw = some v)
    (methodName : d.schema.action = action)
    (groups : (GatewayApply.checked d x v).groups = Resolution.selectedSources (resourcePlan defaults readers)
      (fun k => (HttpRouting.valueAt v k).join))
    (wire : HttpRouting.valueAt v "workspaceFileScopeId" = some (some (.str sid)))
    (unmodified : (Resolution.readerSources (resourcePlan defaults readers)).reverse.lookup "session" = none)
    (entered : GatewayApply.invocation reg src t x r h true = some p) :
    x.liveAtPrepare r.peer = true ∧ p.stream = true ∧ GatewayApply.prepare h ⟨r,d,v⟩ = some p ∧
    (t.role r.peer = "owner" ∨ ∃ i, Remote.permittedAt (x.bindings r.peer (GatewayApply.checked d x v))
      action i (Remote.session sid)) := by
  obtain ⟨sel,had,prepared,mode⟩ := (GatewayApply.invocation_iff ..).1 entered
  obtain ⟨live,d',v',hd,hv,hgate,rfl⟩ := (GatewayApply.admit_iff ..).1 had
  rw [resolved] at hd
  cases hd
  rw [validated] at hv
  cases hv
  refine ⟨live,mode.symm,prepared,?_⟩
  by_cases owner : t.role r.peer = "owner"
  · exact Or.inl owner
  · right
    have role : (t.role r.peer == "owner") = false := by simpa using owner
    obtain ⟨before,after,located⟩ := session_group_parts (GatewayApply.checked d x v).groups sid
      (by rw [groups]; exact session_resource _ _ _ _ (by simp [wire]) unmodified)
    unfold GatewayApply.allowed at hgate
    rw [role,located,show (GatewayApply.checked d x v).action = action from methodName] at hgate
    exact (Presets.ordinary_gate_covers_session action (by decide) _ _ _ _ _ hgate).2


/-- The nominal session ID and path both have a string wire boundary. -/
def decodeText (j : Lean.Json) : Option (Option Lean.Json) :=
  j.getStr?.toOption.map fun text => some (.str text)

def scopeParam : HttpRouting.Param := ⟨"workspaceFileScopeId","lookup","strict",false,decodeText⟩
def pathParam : HttpRouting.Param := ⟨"path","json","strict",false,decodeText⟩

def wireProvider (s : Store) (ref : Scope → Nat) (typeId : Nat) : GatewayApply.Provider :=
  ⟨"workspaceFileScopeId",typeId,fun raw => do
    let j ← raw
    let sid ← j.getStr?.toOption
    return ref (← scopeOf s sid)⟩

/-- With the stock signature, codec and provider, the prepared method receives
    the same scope used by setup, the original path and the invocation signal. -/
theorem arguments_to_ready (s : Store) (b : Backend) (c : Stops) (sid path : String) (out : Ready)
    (h : GatewayApply.Host) (sel : GatewayApply.Selection) (p : GatewayApply.Prepared)
    (ref : Scope → Nat) (l : GatewayApply.Lookup)
    (signature : sel.definition.schema.params = [scopeParam,pathParam])
    (cancel : sel.definition.cancellation = true)
    (wireId : HttpRouting.valueAt sel.values scopeParam.wire = some (some (.str sid)))
    (wirePath : HttpRouting.valueAt sel.values pathParam.wire = some (some (.str path)))
    (desc : sel.definition.lookup scopeParam = some l) (key : l.key = "workspaceFileScope")
    (provider : h.providers "workspaceFileScope" = some (wireProvider s ref l.typeId))
    (prepared : GatewayApply.prepare h sel = some p) (ready : start s b c sid path = some out) :
    out.scope.sid = sid ∧ p.args[0]? = some (.resolved (ref out.scope)) ∧
    p.args[1]? = some (.json (.str path)) ∧ p.args[2]? = some (.signal p.signal) ∧
    b.resolvePath out.scope.root path = some out.targetKey := by
  obtain ⟨hq,_,_,_,ht,_⟩ := (ready_iff ..).1 ready
  obtain ⟨_,_,_,_,slots,last⟩ := GatewayApply.applied_arguments h sel p prepared
  obtain ⟨first,hfirst,a⟩ := slots 0 scopeParam (by simp [signature])
  obtain ⟨second,hsecond,z⟩ := slots 1 pathParam (by simp [signature])
  have idArg : GatewayApply.parameter h sel scopeParam = some (.resolved (ref out.scope)) := by
    simp only [GatewayApply.parameter,wireId]
    simp only [scopeParam] at desc
    simp [scopeParam,desc,key,GatewayApply.resolveLookup,provider,wireProvider,decodeText,gaBadProvider,Lean.Json.getStr?]
    change (((scopeOf s sid).bind fun q => some (ref q)).bind fun n => some (.resolved n : GatewayApply.Arg)) = _
    rw [hq]
    rfl
  have pathArg : GatewayApply.parameter h sel pathParam = some (.json (.str path)) := by
    rw [GatewayApply.parameter,wirePath]
    rfl
  exact ⟨((scope_iff ..).1 hq).1, a.trans (hfirst.symm.trans idArg),
    z.trans (hsecond.symm.trans pathArg), by simpa [signature] using last cancel, ht⟩

end HarnessSecurity.WatchScope
