import PiShellPrefix
import PiInvocation
import «PiShellAuthorityProgram.types»
import «PiChildEnvProgram.types»

namespace HarnessSecurity.PiShellAuthority
open PiInvocation PermissionEntry

/-- Captured at runtime construction or sampled by the actual local backend.
    beforeExec includes constructing the context and output/update handlers.
    timeoutOK is the result of the stock JS finite-number timeout check. -/
structure Launch where
  cwd : String
  contextCwd : String
  commandPrefix : String
  beforeExec : Bool
  timeoutOK : Bool
  abortedAtExec : Bool
  configOK : Bool
  cwdAccessible : Bool
  shell : String
  flags : List String
  transport : String

/-- Operands of one Node spawn request. envCommand records the explicit
    command override only; stdinPipe describes the stream requested at spawn. -/
structure Request where
  image : String
  argv : List String
  cwd : String
  envCommand : Option (String × String)
  stdinPipe : Bool
  deriving BEq, DecidableEq, Repr

def operands (l : Launch) (command : String) : Request :=
  let text := Pure.bashBoundCommand l.commandPrefix command
  ⟨l.shell, if Pure.bashUsesArgv l.transport then l.flags ++ [text] else l.flags,
   Pure.bashBoundCwd l.contextCwd l.cwd,
   if Pure.envTransport l.transport then some (Pure.commandName, text) else none,
   Pure.bashUsesStdin l.transport⟩

def passed (l : Launch) : Check → Bool
  | .timeout => l.timeoutOK
  | .signal => !l.abortedAtExec
  | .config => l.configOK
  | .directory => l.cwdAccessible

def localRequest (l : Launch) (command : String) : Option Request :=
  if l.beforeExec && admissionPath.all (passed l) then some (operands l command) else none

/-- The declaration captured by the selected wrapper must be the original
    Bash tool. Read command from the validated object at tool entry. -/
def dispatched (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch) := do
  let e ← enter route tools c g codec ctx
  guard (e.tool.name == "bash" && e.tool.definition == stock)
  localRequest l (command e.args)

theorem request_iff (l : Launch) (cmd : String) (req : Request) :
    localRequest l cmd = some req ↔ l.beforeExec = true ∧ l.timeoutOK = true ∧
      l.abortedAtExec = false ∧ l.configOK = true ∧ l.cwdAccessible = true ∧ req = operands l cmd := by
  rcases l with ⟨wd,dir,pre,ready,timeOk,aborted,configOk,accessOk,image,flags,transport⟩
  cases ready <;> cases timeOk <;> cases aborted <;> cases configOk <;> cases accessOk <;>
    simp [localRequest,admissionPath,passed,eq_comm]

/-- Distinguish the three command transports. The stdin payload can only be
    delivered after spawn returns a child with a writable stream. -/
theorem request_fields (l : Launch) (cmd : String) :
    let text := if l.commandPrefix = "" then cmd else l.commandPrefix ++ "\n" ++ cmd
    operands l cmd = ⟨l.shell, if l.transport = "argv" then l.flags ++ [text] else l.flags,
      if l.contextCwd = "" then l.cwd else l.contextCwd,
      if l.transport = "env" then some (Pure.commandName,text) else none, decide (l.transport = "stdin")⟩ := by
  simp [operands,Pure.bashBoundCommand,Pure.bashBoundCwd,Pure.bashUsesArgv,Pure.bashUsesStdin,
    Pure.envTransport]

theorem dispatch_iff (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch) (req : Request) :
    dispatched stock route tools c g codec ctx command l = some req ↔
      ∃ e, enter route tools c g codec ctx = some e ∧ e.tool.name = "bash" ∧ e.tool.definition = stock ∧
      localRequest l (command e.args) = some req := by
  cases h : enter route tools c g codec ctx with
  | none => simp [dispatched,h]
  | some e =>
    by_cases n : e.tool.name = "bash" <;> by_cases d : e.tool.definition = stock <;>
      simp [dispatched,h,n,d,guard]

/-- The same occurrence binds registry selection, argument validation, veto,
    cancellation, executable, argv and cwd. This covers model and nested
    invocation via their respective tool lists. -/
theorem spawn_authority (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch) (req : Request)
    (sent : dispatched stock route tools c g codec ctx command l = some req) :
    ∃ (e : PiInvocation.Entry) (raw : Nat), selection tools c = some e.tool ∧ e.tool.name = "bash" ∧ e.tool.definition = stock ∧
      e.id = c.id ∧ codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args ∧
      g.aborted = false ∧ (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      canStart route g.jobAbort = true ∧ ctx = true ∧ l.beforeExec = true ∧ l.timeoutOK = true ∧
      l.abortedAtExec = false ∧ l.configOK = true ∧ l.cwdAccessible = true ∧ req = operands l (command e.args) := by
  obtain ⟨e,entry,name,defn,effect⟩ := (dispatch_iff ..).mp sent
  obtain ⟨sel,⟨raw,pre,val⟩,id,gates⟩ := (enter_iff ..).mp entry
  exact ⟨e,raw,sel,name,defn,id,pre,val,gates.1,gates.2.1,gates.2.2.1,gates.2.2.2,
    (request_iff ..).mp effect⟩

theorem veto_excludes_spawn (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch)
    (installed : g.hook = true) (veto : g.blocked = true) :
    dispatched stock route tools c g codec ctx command l = none := by
  cases h : dispatched stock route tools c g codec ctx command l with
  | none => rfl
  | some req =>
    obtain ⟨_,_,_,_,_,_,_,_,_,allow,_⟩ := spawn_authority _ _ _ _ _ _ _ _ _ _ h
    have denied := (allow installed).2.2
    simp [veto] at denied

/-- The separate stdin write requires a returned child, an available stream,
    and normal completion of the optional error-handler installation. -/
def stdinWrite (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch)
    (streamReady : Bool) : Option String := do
  let e ← enter route tools c g codec ctx
  guard (e.tool.name == "bash" && e.tool.definition == stock)
  let req ← localRequest l (command e.args)
  guard (req.stdinPipe && streamReady)
  return Pure.bashBoundCommand l.commandPrefix (command e.args)

theorem stdin_authority (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch)
    (streamReady : Bool) (text : String)
    (sent : stdinWrite stock route tools c g codec ctx command l streamReady = some text) :
    ∃ e req, enter route tools c g codec ctx = some e ∧
      dispatched stock route tools c g codec ctx command l = some req ∧
      req.stdinPipe = true ∧ streamReady = true ∧ text = Pure.bashBoundCommand l.commandPrefix (command e.args) := by
  cases h : enter route tools c g codec ctx with
  | none => simp [stdinWrite,h] at sent
  | some e =>
    by_cases rightTool : e.tool.name = "bash" ∧ e.tool.definition = stock
    · cases effect : localRequest l (command e.args) with
      | none => simp [stdinWrite,h,rightTool,guard,effect] at sent
      | some req =>
        by_cases ready : req.stdinPipe = true ∧ streamReady = true
        · have eq : Pure.bashBoundCommand l.commandPrefix (command e.args) = text := by
            simpa [stdinWrite,h,rightTool,guard,effect,ready] using sent
          exact ⟨e,req,rfl,by simp [dispatched,h,rightTool,guard,effect],
            ready.1,ready.2,eq.symm⟩
        · simp [stdinWrite,h,rightTool,guard,effect,ready] at sent
    · simp [stdinWrite,h,rightTool,guard] at sent

theorem model_registry (stock : Nat) (cfg : Config) (all : List Tool) (prior reqs : List String)
    (route : PiRoute) (c : Call) (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String)
    (l : Launch) (req : Request)
    (sent : dispatched stock route (loadout cfg (registry cfg all) prior reqs) c g codec ctx command l = some req) :
    c.name ∈ reqs ∧ canActivate cfg (registry cfg all) c.name = true ∧
      ∃ t, registry cfg all c.name = some t ∧ t.name = "bash" ∧ t.definition = stock := by
  obtain ⟨e,h,name,defn,_⟩ := (dispatch_iff ..).mp sent
  obtain ⟨wanted,activated,reg⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ h
  exact ⟨wanted,activated,e.tool,reg,name,defn⟩

theorem nested_registry (stock : Nat) (cfg : Config) (all : List Tool) (active : List String)
    (c : Call) (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch) (req : Request)
    (sent : dispatched stock .direct (nested cfg active (values cfg all)) c g codec ctx command l = some req) :
    Pure.piCallable (cfg.exposure c.name) (active.contains c.name) = true ∧
      ∃ t, registry cfg all c.name = some t ∧ t.name = "bash" ∧ t.definition = stock := by
  obtain ⟨e,h,name,defn,_⟩ := (dispatch_iff ..).mp sent
  obtain ⟨visible,reg⟩ := nested_enter_authority _ _ _ _ _ _ _ _ h
  exact ⟨visible,e.tool,reg,name,defn⟩

/-- For a stock definition and wrapper built by the same AgentSession,
    both the definition and the runner capture that session's configured cwd.
    Reading a stale context throws before the local executor is reached. -/
def sessionRequest (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch)
    (directory staleMessage : String) :=
  if staleMessage = "" then
    dispatched stock route tools c g codec ctx command {l with cwd := directory, contextCwd := directory}
  else none

theorem session_resource (stock : Nat) (route : PiRoute) (tools : List Tool) (c : Call)
    (g : Gates) (codec : Codec) (ctx : Bool) (command : Nat → String) (l : Launch)
    (directory staleMessage : String) (req : Request)
    (h : sessionRequest stock route tools c g codec ctx command l directory staleMessage = some req) :
    staleMessage = "" ∧ req.cwd = directory := by
  unfold sessionRequest at h
  split at h
  · rename_i live
    obtain ⟨e,_,_,_,effect⟩ := (dispatch_iff ..).mp h
    have eq := ((request_iff ..).mp effect).2.2.2.2.2
    exact ⟨live,by rw [eq]; simp [operands,Pure.bashBoundCwd]⟩
  · contradiction

end HarnessSecurity.PiShellAuthority
