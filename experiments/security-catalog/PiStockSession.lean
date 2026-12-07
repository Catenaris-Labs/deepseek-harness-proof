import PiEditAuthority
import PiShellAuthority
import PiStockFactories

namespace HarnessSecurity.PiStockSession
open PiInvocation

inductive Kind | read | bash | edit | write deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .read => "read" | .bash => "bash" | .edit => "edit" | .write => "write"

def Kind.factory : Kind → String
  | .read => "createReadToolDefinition" | .bash => "createBashToolDefinition"
  | .edit => "createEditToolDefinition" | .write => "createWriteToolDefinition"

def kinds := [Kind.read, .bash, .edit, .write]

theorem initial_tools : kinds.map Kind.name = PiToolDefaults.requested := by decide

/-- Object and schema identities of the definition returned by the named factory
    in this construction of the session. Wrappers preserve these identities. -/
structure Session where
  cwd : String
  definition : String → Nat
  schema : String → Nat

def base (s : Session) := PiStockFactories.base.map fun (name, factory) =>
  Tool.mk name (s.definition factory) (s.schema factory)

def original (s : Session) (k : Kind) : Tool :=
  ⟨k.name, s.definition k.factory, s.schema k.factory⟩

theorem factory_lookup (s : Session) (k : Kind) :
    (base s).reverse.find? (fun t => t.name == k.name) = some (original s k) := by
  cases k <;> rfl

/-- Extra registrations are ordered as in the runtime Map. Classification
    follows registration provenance even when two definitions have the same name. -/
theorem selected_definition (cfg : Config) (s : Session) (extra : List Tool) (k : Kind) :
    registry cfg (base s ++ extra) k.name =
      if allowed cfg k.name then
        (extra.reverse.find? (fun t => t.name == k.name)).or (some (original s k))
      else none := by
  rw [registry_by_name, List.reverse_append, List.find?_append, factory_lookup]

/-- Default side of the registry with direct builtins, no exclusions and no
    allowlist. Actual extensions use the separate ordered registration list. -/
def builtinConfig : Config :=
  ⟨fun _ => false, false, fun _ => true, false, fun _ => false, fun _ => "direct"⟩

theorem startup_selections (s : Session) :
    loadout builtinConfig (registry builtinConfig (base s)) [] PiToolDefaults.requested =
      kinds.map (original s) ∧
    nested builtinConfig PiToolDefaults.requested (values builtinConfig (base s)) =
      kinds.map (original s) := by
  constructor <;> rfl

inductive Resource
  | read (op : PiStockRead.Op)
  | write (op : PiStockWrite.Request)
  | edit (op : PiEditAuthority.Request)
  | spawn (op : PiShellAuthority.Request)
  | stdin (command : String)

/-- Host outcomes and fields sampled from the validated argument object at
    body execution. They include cancellation during asynchronous I/O. -/
structure Host where
  paths : PiStockWrite.Paths
  readEnv : PiStockRead.Env
  readArgs : Nat → String × PiStockRead.Range
  readAborted : Bool
  writeArgs : Nat → PiStockWrite.Args
  queueKey : String → PiStockWrite.Resolution
  turn : String → Bool
  io : PiStockWrite.IOState
  editArgs : Nat → Option PiEditAuthority.Args
  editHost : PiEditAuthority.Host
  command : Nat → String
  launch : PiShellAuthority.Launch
  streamReady : Bool
  contextLive : Bool

def resources (s : Session) (h : Host) (k : Kind) (args : Nat) : List Resource :=
  if !h.contextLive then [] else
    match k with
    | .read =>
      let (path, range) := h.readArgs args
      (PiStockRead.run h.paths h.readEnv s.cwd s.cwd path range h.readAborted).map .read
    | .write =>
      (PiStockWrite.perform h.paths s.cwd s.cwd (h.writeArgs args) h.queueKey h.turn h.io).requests.map .write
    | .edit =>
      ((h.editArgs args).toList.flatMap (PiEditAuthority.run h.paths s.cwd s.cwd h.editHost)).map .edit
    | .bash =>
      let l := { h.launch with cwd := s.cwd, contextCwd := s.cwd }
      match PiShellAuthority.localRequest l (h.command args) with
      | none => []
      | some req => .spawn req :: (if req.stdinPipe && h.streamReady then
          [.stdin (Pure.bashBoundCommand l.commandPrefix (h.command args))] else [])

inductive Outcome
  | stopped
  | stock (k : Kind) (e : PiInvocation.Entry) (requests : List Resource)
  | other (e : PiInvocation.Entry)

def observe (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) : Outcome :=
  match enter (PiStockRead.sourceTools cfg (base s ++ extra) origin).1
      (PiStockRead.sourceTools cfg (base s ++ extra) origin).2 c g codec ready with
  | none => .stopped
  | some e =>
    match kinds.find? (fun k => k.name == c.name), extra.reverse.find? (fun t => t.name == c.name) with
    | some k, none => .stock k e (resources s h k e.args)
    | _, _ => .other e

def Outcome.entry : Outcome → Option PiInvocation.Entry
  | .stopped => none
  | .stock _ e _ | .other e => some e

theorem observed_entry (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) :
    (observe cfg s extra origin c g codec ready h).entry =
      enter (PiStockRead.sourceTools cfg (base s ++ extra) origin).1
        (PiStockRead.sourceTools cfg (base s ++ extra) origin).2 c g codec ready := by
  cases en : enter (PiStockRead.sourceTools cfg (base s ++ extra) origin).1
      (PiStockRead.sourceTools cfg (base s ++ extra) origin).2 c g codec ready with
  | none => simp only [observe, en, Outcome.entry]
  | some e =>
    cases nm : kinds.find? (fun x => x.name == c.name) <;>
      cases ex : extra.reverse.find? (fun t => t.name == c.name) <;>
      simp only [observe, en, nm, ex, Outcome.entry]

theorem all_entries_authorized (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (e : PiInvocation.Entry)
    (observed : (observe cfg s extra origin c g codec ready h).entry = some e) :
    registry cfg (base s ++ extra) c.name = some e.tool ∧
    PiEditAuthority.permittedName cfg (base s ++ extra) c.name origin ∧ e.id = c.id ∧
    (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
    (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) := by
  rw [observed_entry] at observed
  obtain ⟨_, args, id, _, hook, _⟩ := (enter_iff ..).mp observed
  cases origin with
  | model route prior names =>
    obtain ⟨mem, active, reg⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ observed
    exact ⟨reg, ⟨mem, active⟩, id, args, hook⟩
  | nested names =>
    obtain ⟨active, reg⟩ := nested_enter_authority _ _ _ _ _ _ _ _ observed
    exact ⟨reg, active, id, args, hook⟩

theorem stock_iff (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (k : Kind) (e : PiInvocation.Entry) (requests : List Resource) :
    observe cfg s extra origin c g codec ready h = .stock k e requests ↔
    enter (PiStockRead.sourceTools cfg (base s ++ extra) origin).1
      (PiStockRead.sourceTools cfg (base s ++ extra) origin).2 c g codec ready = some e ∧
    kinds.find? (fun x => x.name == c.name) = some k ∧
    extra.reverse.find? (fun t => t.name == c.name) = none ∧ requests = resources s h k e.args := by
  cases en : enter (PiStockRead.sourceTools cfg (base s ++ extra) origin).1
      (PiStockRead.sourceTools cfg (base s ++ extra) origin).2 c g codec ready <;>
    cases nm : kinds.find? (fun x => x.name == c.name) <;>
    cases ex : extra.reverse.find? (fun t => t.name == c.name) <;>
    simp_all [observe] <;> grind

theorem stock_authority (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (k : Kind) (e : PiInvocation.Entry) (requests : List Resource)
    (seen : observe cfg s extra origin c g codec ready h = .stock k e requests) :
    c.name = k.name ∧ e.tool = original s k ∧ e.id = c.id ∧
    PiEditAuthority.permittedName cfg (base s ++ extra) c.name origin ∧
    (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
    g.aborted = false ∧ (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
    ready = true ∧ requests = resources s h k e.args := by
  obtain ⟨entered, named, shadow, trace⟩ := (stock_iff ..).mp seen
  have name : k.name = c.name := by simpa using List.find?_some named
  have auth : registry cfg (base s ++ extra) c.name = some e.tool ∧
      PiEditAuthority.permittedName cfg (base s ++ extra) c.name origin := by
    cases origin with
    | model route prior names =>
      obtain ⟨mem, active, reg⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ entered
      exact ⟨reg, mem, active⟩
    | nested names =>
      obtain ⟨active, reg⟩ := nested_enter_authority _ _ _ _ _ _ _ _ entered
      exact ⟨reg, active⟩
  obtain ⟨_, checked, id, abort, hook, _, context⟩ := (enter_iff ..).mp entered
  have reg := auth.1
  have unshadowed : extra.reverse.find? (fun t => t.name == k.name) = none := by simpa [name] using shadow
  rw [← name, selected_definition, unshadowed] at reg
  have retained : e.tool = original s k := by split at reg <;> simp_all
  exact ⟨name.symm, retained, id, auth.2, checked, abort, hook, context, trace⟩

/-- Recover the Node write operands from the classified occurrence. This is
    evaluated with the same cwd and the same argument object as stock_authority. -/
theorem write_operands (s : Session) (h : Host) (args : Nat) (dest data enc : String) :
    Resource.write (.write dest data enc) ∈ resources s h .write args ↔
      h.contextLive = true ∧
      PiStockWrite.target h.paths s.cwd s.cwd (h.writeArgs args) = some dest ∧
      (∃ key, PiStockWrite.queueKey (h.paths.resolve [dest]) (h.queueKey (h.paths.resolve [dest])) = some key ∧
        h.turn key = true) ∧ h.io.poll 0 = false ∧ h.io.mkdirReturned = true ∧ h.io.poll 1 = false ∧
      data = (h.writeArgs args).content ∧ enc = "utf-8" := by
  cases live : h.contextLive <;> simp [resources, live, PiStockWrite.write_iff]

/-- For absolute input the selected session supplies a cwd, but the real
    resolver receives only the normalized absolute path. Any narrower path
    policy must be established separately from stock tool admission. -/
theorem absolute_write_resource (s : Session) (h : Host) (args : Nat) (absolute directory : String)
    (input : PiStockWrite.normalize h.paths true (h.writeArgs args).path = some absolute)
    (cwd : PiStockWrite.normalize h.paths false (Pure.piWriteCwd s.cwd s.cwd) = some directory)
    (isAbsolute : h.paths.isAbsolute absolute = true) (dest data enc : String) :
    Resource.write (.write dest data enc) ∈ resources s h .write args ↔
      h.contextLive = true ∧ h.paths.resolve [absolute] = dest ∧
      (∃ key, PiStockWrite.queueKey (h.paths.resolve [dest]) (h.queueKey (h.paths.resolve [dest])) = some key ∧
        h.turn key = true) ∧ h.io.poll 0 = false ∧ h.io.mkdirReturned = true ∧ h.io.poll 1 = false ∧
      data = (h.writeArgs args).content ∧ enc = "utf-8" := by
  rw [write_operands]
  simp [PiStockWrite.target, input, cwd, isAbsolute]

theorem read_operands (s : Session) (h : Host) (args : Nat) (path : String)
    (seen : Resource.read (.whole path) ∈ resources s h .read args ∨
      Resource.read (.openText path) ∈ resources s h .read args) :
    ∃ base, PiStockRead.checkedPath h.paths s.cwd s.cwd (h.readArgs args).1 = some base ∧
      path = (PiStockRead.selected h.readEnv base).2 ∧
      (h.readEnv.device path).readable = true ∧ h.readAborted = false := by
  cases live : h.contextLive <;> simp [resources, live] at seen
  exact PiStockRead.read_origin _ _ _ _ _ _ _ _ seen

theorem edit_operands (s : Session) (h : Host) (args : Nat) (req : PiEditAuthority.Request)
    (seen : Resource.edit req ∈ resources s h .edit args) :
    ∃ a, h.editArgs args = some a ∧
      PiStockWrite.target h.paths s.cwd s.cwd ⟨a.path, ""⟩ = some req.path := by
  cases live : h.contextLive <;> simp [resources, live] at seen
  cases decoded : h.editArgs args with
  | none => simp [decoded] at seen
  | some a =>
    have ran : req ∈ PiEditAuthority.run h.paths s.cwd s.cwd h.editHost a := by simpa [decoded] using seen
    cases empty : a.edits.isEmpty <;> simp [PiEditAuthority.run, empty] at ran
    cases dest : PiStockWrite.target h.paths s.cwd s.cwd ⟨a.path, ""⟩ <;> simp [dest] at ran
    rename_i path
    cases queue : PiStockWrite.queueKey (h.paths.resolve [path]) (h.editHost.resolveKey (h.paths.resolve [path])) <;> simp [queue] at ran
    rename_i key
    cases owns : h.editHost.turn key <;> simp [owns] at ran
    exact ⟨a, rfl, by simpa [PiEditAuthority.callback_target _ _ _ _ ran] using dest⟩

theorem bash_operands (s : Session) (h : Host) (args : Nat) (req : PiShellAuthority.Request)
    (seen : Resource.spawn req ∈ resources s h .bash args) :
    h.contextLive = true ∧ req.cwd = s.cwd ∧
    req = PiShellAuthority.operands { h.launch with cwd := s.cwd, contextCwd := s.cwd } (h.command args) := by
  cases live : h.contextLive with
  | false => simp [resources, live] at seen
  | true =>
    let l := { h.launch with cwd := s.cwd, contextCwd := s.cwd }
    cases issued : PiShellAuthority.localRequest l (h.command args) with
    | none => simp [resources, live, ← show l = { h.launch with cwd := s.cwd, contextCwd := s.cwd } from rfl, issued] at seen
    | some actual =>
      have belongs : req = actual := by
        change Resource.spawn req ∈ (if !h.contextLive then [] else
          match PiShellAuthority.localRequest l (h.command args) with
          | none => []
          | some r => .spawn r :: (if r.stdinPipe && h.streamReady then
            [.stdin (Pure.bashBoundCommand l.commandPrefix (h.command args))] else [])) at seen
        rw [issued] at seen
        cases pipe : actual.stdinPipe <;> cases ready : h.streamReady <;> simpa [live, pipe, ready] using seen
      have result := ((PiShellAuthority.request_iff ..).mp issued).2.2.2.2.2
      exact ⟨rfl, by simp [belongs, result, PiShellAuthority.operands, Pure.bashBoundCwd, l], belongs.trans result⟩

theorem final_veto (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (installed : g.hook = true) (denied : g.blocked = true) :
    observe cfg s extra origin c g codec ready h = .stopped := by
  cases en : enter (PiStockRead.sourceTools cfg (base s ++ extra) origin).1
      (PiStockRead.sourceTools cfg (base s ++ extra) origin).2 c g codec ready with
  | none => simp [observe, en]
  | some e =>
    have pass := ((enter_iff ..).mp en).2.2.2.2.1 installed
    simp_all

end HarnessSecurity.PiStockSession
