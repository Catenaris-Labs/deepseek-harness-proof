import DynamicTools
import «HostApprovalProgram.types»

namespace HarnessSecurity.HostApproval

/-- The four fields the browser reads from its stored request. -/
structure Selection where
  agent : String
  plugin : String
  pkg : String
  mode : String
  deriving DecidableEq, Repr

structure BrowserRow extends Selection where
  needs : Bool

structure Call extends Selection where
  request : String
  future : Bool
  deriving DecidableEq, Repr

/-- Only a new Host call is observable here. An already running orchestration
    returns its existing promise without issuing another call. -/
def page (requests : String → Option BrowserRow) (busy : String → Bool)
    (id : String) (future : Bool) : Option Call := do
  let row ← requests id
  if Pure.haSkip false row.needs || busy row.plugin then none
  else some ⟨row.toSelection,id,future⟩

/-- A newly opened event which already has authorization enters drive without
    a user action. startHost supplies false for the absent future-grant flag. -/
def pageOpen (row : BrowserRow) (busy : String → Bool) (id : String) : Option Call :=
  if row.needs || busy row.plugin then none else some ⟨row.toSelection,id,false⟩

structure Ticket where
  plugin : String
  pkg : String
  mode : String
  runId : String
  needs : Bool

structure Latest where
  runId : String
  status : String

structure Activation where
  call : Call
  runId : String
  attaching : Bool
  grantVersion : Bool
  grantFuture : Bool
  deriving DecidableEq, Repr

/-- Host snapshot at entry to runHostHalf with a non-null request ID.
    Active run identity and latest attempt identity are separate reads. -/
structure Host where
  plugins : String → Option DynamicTools.Plugin
  starting : String → Bool
  requests : String → Option Ticket
  latest : String → Option Latest
  active : String → Option String

def eligible (p : DynamicTools.Plugin) (s : Host) (c : Call) : Bool :=
  p.sessionId == c.agent && (p.packages c.pkg).isSome &&
    !Pure.dtBadMode c.mode p.current.isSome (p.current == some c.pkg) && !s.starting c.plugin

def ticketMatches (t : Ticket) (c : Call) : Bool :=
  !Pure.haWrongTicket false t.plugin t.pkg t.mode c.plugin c.pkg c.mode

def live (a : Latest) (t : Ticket) : Bool :=
  !Pure.haWrongAttempt false a.runId t.runId a.status (Pure.haExpected t.needs) t.needs

def handoff (s : Host) (c : Call) (a : Latest) (t : Ticket) : Activation :=
  ⟨c,a.runId,s.active c.plugin == some a.runId,t.needs,t.needs && c.future⟩

/-- Observe grant writes and arguments at the entry to activate. These writes
    occur before the awaited activation can return a failure. -/
def host (s : Host) (c : Call) : Option Activation := do
  let p ← s.plugins c.plugin
  guard (eligible p s c)
  let t ← s.requests c.request
  guard (ticketMatches t c)
  let a ← s.latest c.plugin
  guard (live a t)
  return handoff s c a t

theorem page_iff (requests : String → Option BrowserRow) (busy : String → Bool)
    (id : String) (future : Bool) (c : Call) :
    page requests busy id future = some c ↔
      ∃ row, requests id = some row ∧ row.needs = true ∧ busy row.plugin = false ∧
        ⟨row.toSelection,id,future⟩ = c := by
  cases h : requests id with
  | none => simp [page,h]
  | some row =>
    cases hn : row.needs <;> cases hb : busy row.plugin <;>
      simp [page,h,hn,hb,Pure.haSkip]

theorem ticket_fields (t : Ticket) (c : Call) :
    ticketMatches t c = true ↔ t.plugin = c.plugin ∧ t.pkg = c.pkg ∧ t.mode = c.mode := by
  simp [ticketMatches,Pure.haWrongTicket]

/-- Characterizes the actual Host condition, including the status expression
    in the pinned source. Only the automatic branch restricts the status. -/
theorem latest_fields (a : Latest) (t : Ticket) :
    live a t = true ↔ a.runId = t.runId ∧
      (t.needs = true ∨ a.status = "starting-host" ∨ a.status = "client-pending") := by
  cases hn : t.needs <;> simp [live,Pure.haWrongAttempt,Pure.haExpected,hn]

theorem host_iff (s : Host) (c : Call) (out : Activation) :
    host s c = some out ↔
      ∃ p t a, s.plugins c.plugin = some p ∧ eligible p s c = true ∧
        s.requests c.request = some t ∧ ticketMatches t c = true ∧
        s.latest c.plugin = some a ∧ live a t = true ∧ handoff s c a t = out := by
  cases hp : s.plugins c.plugin with
  | none => simp [host,hp]
  | some p =>
    cases he : eligible p s c <;> simp [host,hp,he]
    cases ht : s.requests c.request with
    | none => simp
    | some t =>
      cases hm : ticketMatches t c <;> simp [hm]
      cases ha : s.latest c.plugin with
      | none => simp
      | some a => cases hl : live a t <;> simp [hl]

/-- Compose the browser's stored selection with the Host's independent lookup.
    The bridge forwards the six arguments in order. The caller supplies the
    Host snapshot at delivery; it can differ from the page's earlier view. -/
theorem approval_binding (requests : String → Option BrowserRow) (busy : String → Bool)
    (id : String) (future : Bool) (s : Host) (out : Activation)
    (accepted : (page requests busy id future >>= host s) = some out) :
    ∃ row p t, requests id = some row ∧ row.needs = true ∧
      out.call = ⟨row.toSelection,id,future⟩ ∧
      s.plugins row.plugin = some p ∧ p.sessionId = row.agent ∧ (p.packages row.pkg).isSome = true ∧
      s.requests id = some t ∧ t.plugin = row.plugin ∧ t.pkg = row.pkg ∧ t.mode = row.mode ∧
      out.runId = t.runId ∧ out.grantVersion = t.needs ∧ out.grantFuture = (t.needs && future) := by
  obtain ⟨c,hc,hout⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨row,hr,hn,_,rfl⟩ := (page_iff ..).mp hc
  obtain ⟨p,t,a,hp,he,ht,hm,_,hl,rfl⟩ := (host_iff ..).mp hout
  obtain ⟨hPlugin,hPkg,hMode⟩ := (ticket_fields ..).mp hm
  have hOwner := he
  simp [eligible,Bool.and_eq_true,and_assoc] at hOwner
  exact ⟨row,p,t,hr,hn,rfl,hp,hOwner.1,hOwner.2.1,ht,hPlugin,hPkg,hMode,
    ((latest_fields ..).mp hl).1,rfl,rfl⟩

theorem automatic_grants (row : BrowserRow) (busy : String → Bool) (id : String)
    (s : Host) (t : Ticket) (out : Activation) (atId : s.requests id = some t)
    (authorized : t.needs = false) (accepted : (pageOpen row busy id >>= host s) = some out) :
    out.call = ⟨row.toSelection,id,false⟩ ∧ out.grantVersion = false ∧ out.grantFuture = false := by
  obtain ⟨c,hc,hout⟩ := Option.bind_eq_some_iff.mp accepted
  unfold pageOpen at hc
  split at hc <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst c
  obtain ⟨_,ticket,a,_,_,ht,_,_,_,rfl⟩ := (host_iff ..).mp hout
  change s.requests id = some ticket at ht
  rw [atId] at ht
  cases Option.some.inj ht
  simp [handoff,authorized]

structure ClientPackage where
  name : String
  code : Option String

structure Running where
  runId : String
  pkg : String

structure Started extends Running where
  startedHere : Bool

/-- Identity returned by startFresh, assuming normal completion of callbacks
    and of any retraction. startHost can report a load failure. Definition ID
    is a field of the retrieved package, distinct in the model from the key. -/
def startFresh (a : Activation) (definitionId : String) (prior : Option Running)
    (hasHost hostFailed : Bool) : Option Started :=
  if Pure.haAttach a.attaching (prior.map Running.pkg == some definitionId)
      (prior.map Running.runId == some a.runId) then some ⟨⟨a.runId,definitionId⟩,false⟩
  else if hasHost && hostFailed then none else some ⟨⟨a.runId,definitionId⟩,true⟩

theorem start_identity (a : Activation) (definitionId : String) (prior : Option Running)
    (hasHost failed : Bool) (result : Started) (ok : startFresh a definitionId prior hasHost failed = some result) :
    result.runId = a.runId ∧ result.pkg = definitionId ∧
      (result.startedHere = false → ∃ r, prior = some r ∧ r.pkg = definitionId ∧ r.runId = a.runId) := by
  unfold startFresh at ok
  split at ok
  next h =>
    cases Option.some.inj ok
    cases prior with
    | none => simp [Pure.haAttach] at h
    | some r =>
      simp [Pure.haAttach] at h
      exact ⟨rfl,rfl,fun _ => ⟨r,rfl,h.2.1,h.2.2⟩⟩
  next =>
    split at ok
    · contradiction
    · cases Option.some.inj ok
      simp

structure Installed where
  owner : String
  run : Option Running
  packages : String → Option ClientPackage

structure Load where
  agent : String
  plugin : String
  pkg : String
  runId : String
  name : String
  code : String
  deriving DecidableEq, Repr

/-- After startHost returns, drive asks for the returned run ID and passes the
    successful reply to the Client loader. Read the registry at this later time. -/
def clientLoad (plugins : String → Option Installed) (agent plugin runId : String) : Option Load := do
  let p ← plugins plugin
  guard (p.owner == agent)
  let active ← p.run
  guard (!Pure.haWrongRead false active.runId runId)
  let pkg ← p.packages active.pkg
  let code ← pkg.code
  return ⟨agent,plugin,active.pkg,runId,pkg.name,code⟩

theorem loaded_source_iff (plugins : String → Option Installed) (agent plugin runId : String) (out : Load) :
    clientLoad plugins agent plugin runId = some out ↔
      ∃ p active pkg code, plugins plugin = some p ∧ p.owner = agent ∧ p.run = some active ∧
        active.runId = runId ∧ p.packages active.pkg = some pkg ∧ pkg.code = some code ∧
        Load.mk agent plugin active.pkg runId pkg.name code = out := by
  cases hp : plugins plugin with
  | none => simp [clientLoad,hp]
  | some p =>
    by_cases owner : p.owner = agent <;> simp [clientLoad,hp,owner]
    cases ha : p.run with
    | none => simp
    | some a =>
      by_cases same : a.runId = runId <;> simp [Pure.haWrongRead,same]
      cases hk : p.packages a.pkg with
      | none => simp
      | some k => cases hc : k.code <;> simp [hc]

structure Definition where
  id : String
  name : String
  clientCode : Option String

/-- Chronological successful writes to the selected plugin's package map.
    A new plugin starts with an empty map. -/
def definitionAt (writes : List Definition) (key : String) : Option Definition :=
  writes.reverse.find? (fun d => d.id == key)

theorem define_updates (writes : List Definition) (d : Definition) (key : String) :
    definitionAt (writes ++ [d]) key = if d.id == key then some d else definitionAt writes key := by
  by_cases h : d.id = key <;> simp [definitionAt,h]

theorem definition_key (writes : List Definition) (key : String) (d : Definition)
    (lookup : definitionAt writes key = some d) : d.id = key := by
  simpa [definitionAt] using List.find?_some lookup

/-- From the approval ID to the exact code passed to the loader. The package
    table stores each definition under its own ID. The runtime can change while
    promises are awaited, so require the returned run to be installed at read. -/
theorem approved_client_load (rows : String → Option BrowserRow) (busy : String → Bool)
    (id : String) (future : Bool) (s : Host) (a : Activation)
    (approved : (page rows busy id future >>= host s) = some a)
    (writes : List Definition) (definition : Definition) (selected : definitionAt writes a.call.pkg = some definition)
    (prior : Option Running) (hasHost failed : Bool) (result : Started)
    (started : startFresh a definition.id prior hasHost failed = some result)
    (plugins : String → Option Installed) (atRead : Installed)
    (present : plugins a.call.plugin = some atRead) (current : atRead.run = some result.toRunning)
    (out : Load) (loaded : clientLoad plugins a.call.agent a.call.plugin result.runId = some out) :
    ∃ row t pkg, rows id = some row ∧ s.requests id = some t ∧
      out.agent = row.agent ∧ out.plugin = row.plugin ∧ out.pkg = row.pkg ∧ out.runId = t.runId ∧
      atRead.packages row.pkg = some pkg ∧ pkg.code = some out.code ∧ pkg.name = out.name := by
  obtain ⟨row,p,t,hr,_,hcall,_,_,_,ht,_,_,_,hid,_,_⟩ := approval_binding rows busy id future s a approved
  obtain ⟨hrun,hpkg,_⟩ := start_identity a definition.id prior hasHost failed result started
  obtain ⟨actual,run,pkg,code,hactual,_,hactive,_,hdefinition,hcode,rfl⟩ := (loaded_source_iff ..).mp loaded
  rw [present] at hactual
  cases Option.some.inj hactual
  rw [current] at hactive
  cases Option.some.inj hactive
  have key : result.pkg = row.pkg := by rw [hpkg,definition_key writes _ definition selected,hcall]
  exact ⟨row,t,pkg,hr,ht,congrArg (fun (c : Call) => c.agent) hcall,
    congrArg (fun (c : Call) => c.plugin) hcall,key,hrun.trans hid,key ▸ hdefinition,hcode,rfl⟩

end HarnessSecurity.HostApproval
