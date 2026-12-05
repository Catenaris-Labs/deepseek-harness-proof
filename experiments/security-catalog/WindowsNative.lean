import WindowsRunner
import WindowsNativeData
import JsText
import «WindowsNativeProgram.types»

namespace HarnessSecurity.WindowsNative
open WindowsNativeData WindowsRunner

private def slashes (n : Nat) := String.ofList (List.replicate n '\\')

private def quotedTail : List Char → Nat → String
  | [],n => slashes (2*n) ++ "\""
  | c :: rest,n =>
    if c = '\\' then quotedTail rest (n+1)
    else if c = '"' then slashes (2*n+1) ++ "\"" ++ quotedTail rest 0
    else slashes n ++ String.singleton c ++ quotedTail rest 0

def quote (s : String) : String :=
  if s.isEmpty then "\"\"" else
  if s.toList.any (fun c => JsText.whitespace c || c == '"') then "\"" ++ quotedTail s.toList 0 else s

def commandLine (c : Child) := String.intercalate " " ((c.command :: c.args).map quote)

structure Mint where
  parent : Nat
  flags : Nat
  sids : List Nat
  deriving BEq, DecidableEq, Repr

structure TokenHost where
  /-- Constructor, SID parsing, directory/grant preparation and logon lookup completed. -/
  beforeMint : Bool
  parent : Nat
  logon : Nat
  world : Nat
  low : Nat
  sid : String → Nat
  createCode : Nat
  newToken : Option Nat
  /-- Includes Low-label lookup length and buffer preparation before SetTokenInformation. -/
  lowPrepared : Bool
  lowSet : Bool
  /-- Existing default DACL was read and the merged DACL was obtained. -/
  daclPrepared : Bool
  daclSet : Bool
  parentClosed : Bool

/-- Relative paths are computed on the two native realpaths. Failure to obtain
either one (or the relation) gives none. The observations are stable per call. -/
structure Geometry where
  resolve : String → String
  directory : String → Bool
  relative : String → String → Option String
  absolute : String → Bool

def contains (g : Geometry) (root candidate : String) : Option Bool := do
  let rel ← g.relative root candidate
  return Pure.nativeInside rel (g.absolute rel) (rel.startsWith "..\\")

def verifiedPaths (g : Geometry) (cfg : Config) : Bool :=
  let roots := cfg.writable.map g.resolve
  roots.all g.directory && match cfg.tempDir with
  | none => true
  | some dir => g.directory dir && roots.all fun root =>
      contains g root dir == some false && contains g dir root == some false

def withPaths (g : Geometry) (h : TokenHost) (cfg : Config) :=
  {h with beforeMint := h.beforeMint && verifiedPaths g cfg}

def writePointers (h : TokenHost) (cfg : Config) :=
  ((cfg.workSid.toList ++ cfg.tempSid.toList).map h.sid)

def mint (h : TokenHost) (cfg : Config) : Option Mint := do
  guard h.beforeMint
  let read := Pure.nativeReadOnly cfg.mode
  let writes := writePointers h cfg
  guard (read || !Pure.nativeNoWrite writes.length)
  return ⟨h.parent,tokenFlags,restricting read h.logon h.world writes⟩

def minted (h : TokenHost) (cfg : Config) : Option Nat := do
  let _ ← mint h cfg
  guard (!Pure.nativeCreateFailed h.createCode)
  h.newToken

def integrity (h : TokenHost) (cfg : Config) : Option (Nat × Nat) := do
  let token ← minted h cfg
  guard h.lowPrepared
  return (token,h.low)

def defaultSid (h : TokenHost) (cfg : Config) :=
  ((cfg.tempSid.orElse fun _ => cfg.workSid).map h.sid).getD h.world

def defaultDacl (h : TokenHost) (cfg : Config) : Option (Nat × Nat) := do
  let (token,_) ← integrity h cfg
  guard (h.lowSet && h.daclPrepared)
  return (token,defaultSid h cfg)

def published (h : TokenHost) (cfg : Config) : Option Nat := do
  let (token,_) ← defaultDacl h cfg
  guard (h.daclSet && h.parentClosed)
  return token

theorem readonly_mint (h : TokenHost) (cfg : Config) (read : cfg.mode = "read-only")
    (entered : h.beforeMint = true) : mint h cfg = some ⟨h.parent,9,[h.logon,h.world]⟩ := by
  simp [mint,entered,Pure.nativeReadOnly,read,tokenFlags,restricting]

theorem writable_mint (h : TokenHost) (cfg : Config) (w t : String)
    (write : cfg.mode = "workspace-write") (ws : cfg.workSid = some w) (ts : cfg.tempSid = some t)
    (entered : h.beforeMint = true) :
    mint h cfg = some ⟨h.parent,9,[h.logon,h.world,h.sid w,h.sid t]⟩ ∧ defaultSid h cfg = h.sid t := by
  simp [mint,writePointers,defaultSid,entered,Pure.nativeReadOnly,Pure.nativeNoWrite,write,ws,ts,tokenFlags,restricting]

theorem published_iff (h : TokenHost) (cfg : Config) (token : Nat) :
    published h cfg = some token ↔
    (mint h cfg).isSome = true ∧ h.createCode ≠ 0 ∧ h.newToken = some token ∧
      h.lowPrepared = true ∧ h.lowSet = true ∧ h.daclPrepared = true ∧ h.daclSet = true ∧
      h.parentClosed = true := by
  cases req : mint h cfg <;> cases hd : h.newToken <;>
    simp [published,defaultDacl,integrity,minted,req,hd,Option.bind_assoc,Option.bind_eq_some_iff,
      Pure.nativeCreateFailed,guard]
  all_goals grind

theorem adjusted_before_publication (h : TokenHost) (cfg : Config) (token : Nat)
    (ok : published h cfg = some token) :
    integrity h cfg = some (token,h.low) ∧ h.lowSet = true ∧
      defaultDacl h cfg = some (token,defaultSid h cfg) ∧ h.daclSet = true ∧ h.parentClosed = true := by
  obtain ⟨someReq,code,handle,prep,low,acl,installed,closed⟩ := (published_iff _ _ _).mp ok
  cases req : mint h cfg with
  | none => simp [req] at someReq
  | some m =>
    simp [defaultDacl,integrity,minted,req,Pure.nativeCreateFailed,code,handle,prep,low,acl,installed,closed]

structure JobHost where
  cwd : String
  job : Option Nat
  limitSet : Bool
  /-- Inherited handles and startup/process buffers are ready for the call. -/
  stdioReady : Bool
  createCode : Nat
  /-- Cleanup after create and decoding the returned PROCESS_INFORMATION completed. -/
  decoded : Bool
  process : Option Nat
  thread : Option Nat
  pid : Nat
  assignOK : Bool
  resumeCode : Nat

structure Request where
  token : Nat
  line : String
  cwd : String
  flags : Nat
  deriving BEq, DecidableEq, Repr

structure Assigned where
  job : Nat
  process : Nat
  thread : Nat
  deriving BEq, DecidableEq, Repr

def jobLimit (h : TokenHost) (j : JobHost) (c : Child) : Option (Nat × Nat) := do
  let _ ← published h c.config
  let job ← j.job
  return (job,killOnClose)

def create (h : TokenHost) (j : JobHost) (c : Child) : Option Request := do
  let token ← published h c.config
  let _ ← j.job
  guard (j.limitSet && j.stdioReady)
  return ⟨token,commandLine c,j.cwd,suspended⟩

def assign (h : TokenHost) (j : JobHost) (c : Child) : Option Assigned := do
  let _ ← create h j c
  guard (!Pure.nativeCreateFailed j.createCode && j.decoded)
  let job ← j.job
  let process ← j.process
  let thread ← j.thread
  return ⟨job,process,thread⟩

def resume (h : TokenHost) (j : JobHost) (c : Child) : Option Assigned := do
  let handles ← assign h j c
  guard j.assignOK
  return handles

def returnedPid (h : TokenHost) (j : JobHost) (c : Child) : Option Nat := do
  let _ ← resume h j c
  guard (!Pure.nativeResumeFailed j.resumeCode)
  return j.pid

theorem create_iff (h : TokenHost) (j : JobHost) (c : Child) (req : Request) :
    create h j c = some req ↔
    published h c.config = some req.token ∧ j.job.isSome = true ∧ j.limitSet = true ∧ j.stdioReady = true ∧
    req.line = commandLine c ∧ req.cwd = j.cwd ∧ req.flags = 4 := by
  cases req with
  | mk token line cwd flags =>
    cases pub : published h c.config <;> cases job : j.job <;>
      simp [create,pub,job,suspended,guard]
    all_goals grind

theorem private_temp_disjoint (h : TokenHost) (g : Geometry) (j : JobHost) (c : Child)
    (dir root : String) (req : Request) (privateDir : c.config.tempDir = some dir)
    (member : root ∈ c.config.writable)
    (sent : create (withPaths g h c.config) j c = some req) :
    g.directory (g.resolve root) = true ∧ g.directory dir = true ∧
      contains g (g.resolve root) dir = some false ∧ contains g dir (g.resolve root) = some false := by
  have facts := (create_iff _ _ _ _).mp sent
  have check := ((published_iff _ _ _).mp facts.1).1
  have valid : verifiedPaths g c.config = true := by
    cases v : verifiedPaths g c.config <;> simp_all [mint,withPaths]
  simp only [verifiedPaths,privateDir,Bool.and_eq_true,List.all_eq_true] at valid
  have selected := List.mem_map_of_mem (f := g.resolve) member
  obtain ⟨allDirs,temp,relations⟩ := valid
  obtain ⟨forward,back⟩ := relations _ selected
  exact ⟨allDirs _ selected,temp,beq_iff_eq.mp forward,beq_iff_eq.mp back⟩

theorem resume_origin (h : TokenHost) (j : JobHost) (c : Child) (a : Assigned)
    (hit : resume h j c = some a) :
    ∃ req, create h j c = some req ∧ jobLimit h j c = some (a.job,8192) ∧
      j.createCode ≠ 0 ∧ j.decoded = true ∧ j.job = some a.job ∧ j.process = some a.process ∧
      j.thread = some a.thread ∧ j.assignOK = true := by
  cases sent : create h j c with
  | none => simp [resume,assign,sent] at hit
  | some req =>
    have facts := (create_iff _ _ _ _).mp sent
    cases job : j.job <;> cases process : j.process <;> cases thread : j.thread <;>
      simp [resume,assign,sent,job,process,thread,guard,Pure.nativeCreateFailed] at hit
    refine ⟨req,rfl,?_,?_⟩
    all_goals simp [jobLimit,facts.1,job,killOnClose]
    all_goals grind

theorem returned_requires_resume (h : TokenHost) (j : JobHost) (c : Child) (n : Nat) :
    returnedPid h j c = some n ↔ (resume h j c).isSome = true ∧ j.resumeCode ≠ 4294967295 ∧ n = j.pid := by
  cases resumed : resume h j c <;> simp [returnedPid,resumed,Pure.nativeResumeFailed,guard]
  all_goals grind

open WindowsGrant ShellLaunch in
theorem stock_create (base : ShellProfiles.Resources) (hash : Hash) (grants : List Call) (call : Call)
    (probe : Probe) (shells : List Invocation) (p : Escalation.Policy) (session : String) (cmd : Command)
    (time : Timing) (sp : Spawn) (runner : WindowsRunner.Host) (native : TokenHost) (job : JobHost)
    (req : Request) (mode : p.mode = "workspace-write") (sid : p.sessionId = some session)
    (sent : let h := ShellProfiles.host (resources base hash grants call) "win32" probe
      (prepared h p cmd (after h none shells) time).spawn = some sp)
    (created : ((run runner hash (sp.argv.drop base.windowsExe.length)).bind (create native job)) = some req) :
    let root := base.fs.canonical p.workspaceRoot
    ∃ cap, RootIssued hash (atPair call session root :: grants) root ∧
      Issued hash (atPair call session root :: grants) (session,root) cap ∧
      workspace hash root ≠ cap.sid ∧
      mint native (managedChild runner hash root cap.dir cmd.pwshExe (inner "win32" cmd).tail).config =
        some ⟨native.parent,9,[native.logon,native.world,native.sid (workspace hash root),native.sid cap.sid]⟩ ∧
      native.newToken = some req.token ∧
      defaultDacl native (managedChild runner hash root cap.dir cmd.pwshExe (inner "win32" cmd).tail).config =
        some (req.token,native.sid cap.sid) ∧ native.lowSet = true ∧ native.daclSet = true ∧ req.flags = 4 ∧ req.cwd = job.cwd ∧
      req.line = commandLine (managedChild runner hash root cap.dir cmd.pwshExe (inner "win32" cmd).tail) := by
  obtain ⟨out,work',temp',distinct',ran⟩ :=
    stock_to_child base hash grants call probe shells p session cmd time sp runner mode sid sent
  rw [ran] at created
  split at created
  · simp only [Option.bind_some] at created
    have facts := (create_iff _ _ _ _).mp created
    have checked := (published_iff _ _ _).mp facts.1
    have entered : native.beforeMint = true := by
      cases gate : native.beforeMint <;> simp_all [mint]
    have issued := temp'
    obtain ⟨_,x,_,_,_,_,_,_,made⟩ := issued
    have equality := ((provision_iff hash x out).mp made).2.2.2
    have token := writable_mint native
      (managedChild runner hash (base.fs.canonical p.workspaceRoot) out.dir cmd.pwshExe (inner "win32" cmd).tail).config
      _ _ rfl rfl rfl entered
    obtain ⟨_,low,acl,installed,_⟩ := adjusted_before_publication _ _ _ facts.1
    obtain ⟨_,_,_,_,line,cwd,flags⟩ := facts
    refine ⟨out,work',temp',distinct',?_,checked.2.2.1,?_,low,installed,flags,cwd,line⟩
    · simpa only [equality] using token.1
    · simpa only [equality,token.2] using acl
  · simp at created

/-- Replace the runner's init outcome with the result for the configuration it
actually parsed. These functions project native requests, without repeating
any side effects of initialization. -/
def throughRunner {α : Type} (observe : TokenHost → JobHost → Child → Option α)
    (runner : WindowsRunner.Host) (g : Geometry) (native : TokenHost) (job : JobHost)
    (hash : WindowsGrant.Hash) (argv : List String) : Option α := do
  let p ← parse {} argv
  let cfg ← config runner hash p
  let host := withPaths g native cfg
  guard ((published host cfg).isSome && (!cfg.tempDir.isSome || runner.setTMP && runner.setTEMP))
  observe host job ⟨cfg,p.command,p.args,runner.pipe⟩

private theorem through_create (runner : WindowsRunner.Host) (g : Geometry) (native : TokenHost)
    (job : JobHost) (hash : WindowsGrant.Hash) (argv : List String) :
    throughRunner create runner g native job hash argv =
      (run {runner with init := true} hash argv).bind (fun c => create (withPaths g native c.config) job c) := by
  cases p : parse {} argv with
  | none => simp [throughRunner,run,p]
  | some parsed =>
    have same : config {runner with init := true} hash parsed = config runner hash parsed := rfl
    cases cfg : config runner hash parsed with
    | none => simp [throughRunner,run,p,same,cfg]
    | some x =>
      cases tok : published (withPaths g native x) x <;>
        simp [throughRunner,run,p,same,cfg,create,tok,guard]
      all_goals split <;> simp_all

open WindowsGrant ShellLaunch in
theorem stock_dispatch_iff (base : ShellProfiles.Resources) (hash : Hash) (grants : List Call)
    (call : Call) (probe : Probe) (shells : List Invocation) (p : Escalation.Policy) (session : String)
    (cmd : Command) (time : Timing) (sp : Spawn) (runner : WindowsRunner.Host) (g : Geometry)
    (native : TokenHost) (job : JobHost) (mode : p.mode = "workspace-write") (sid : p.sessionId = some session)
    (sent : let h := ShellProfiles.host (resources base hash grants call) "win32" probe
      (prepared h p cmd (after h none shells) time).spawn = some sp) :
    let root := base.fs.canonical p.workspaceRoot
    ∃ cap, RootIssued hash (atPair call session root :: grants) root ∧
      Issued hash (atPair call session root :: grants) (session,root) cap ∧ workspace hash root ≠ cap.sid ∧
      ∀ req, let child := managedChild runner hash root cap.dir cmd.pwshExe (inner "win32" cmd).tail
        throughRunner create runner g native job hash (sp.argv.drop base.windowsExe.length) = some req ↔
        (runner.directory root && runner.directory cap.dir && runner.outside root cap.dir &&
          runner.console && runner.setTMP && runner.setTEMP) = true ∧
        native.beforeMint = true ∧ verifiedPaths g child.config = true ∧
        native.createCode ≠ 0 ∧ native.newToken = some req.token ∧ native.lowPrepared = true ∧
        native.lowSet = true ∧ native.daclPrepared = true ∧ native.daclSet = true ∧ native.parentClosed = true ∧
        job.job.isSome = true ∧ job.limitSet = true ∧ job.stdioReady = true ∧
        req.line = commandLine child ∧ req.cwd = job.cwd ∧ req.flags = 4 := by
  obtain ⟨cap,work,temp,distinct,ran⟩ := stock_to_child base hash grants call probe shells p session
    cmd time sp {runner with init := true} mode sid sent
  refine ⟨cap,work,temp,distinct,?_⟩
  intro req
  rw [through_create,ran]
  split
  · rename_i allow
    simp only [ready,Bool.and_true] at allow
    simp only [Option.bind_some,create_iff,published_iff]
    simp [withPaths,mint,managedChild,writePointers,Pure.nativeNoWrite,Pure.nativeReadOnly,allow,guard]
    grind
  · rename_i deny
    simp only [ready,Bool.and_true] at deny
    simp [deny]

open WindowsGrant ShellLaunch in
/-- A per-call widening from the selected read-only session reaches this
native request only through a bound approval and the same two grant histories. -/
theorem approval_to_native (base : ShellProfiles.Resources) (hash : Hash) (grants : List WindowsGrant.Call)
    (grantCall : WindowsGrant.Call) (probe : Probe) (shells : List Invocation)
    (p : Escalation.Policy) (call : Escalation.Call) (args : Escalation.Args) (d : Escalation.Decision)
    (log : List Escalation.Event) (session : String) (cmd : Command) (time : Timing) (sp : Spawn)
    (runner : WindowsRunner.Host) (g : Geometry) (native : TokenHost) (job : JobHost) (req : Request)
    (standing : (Escalation.savedFor call log).mode.getD p.mode = "read-only")
    (sessionId : p.sessionId = some session) (delivered : deliveredMode sp.authority = "workspace-write")
    (sent : let h := ShellProfiles.host (resources base hash grants grantCall) "win32" probe
      (tool h p call args d log cmd (after h none shells) time).spawn = some sp)
    (created : throughRunner create runner g native job hash (sp.argv.drop base.windowsExe.length) = some req) :
    let root := base.fs.canonical p.workspaceRoot
    ∃ why cap, args.desired = some "workspace-write" ∧ args.justification = some why ∧ args.blank = false ∧
      Escalation.admitted call {d with policy := (Escalation.savedFor call log).policy.getD d.policy} ∧
      (Escalation.fromHistory .pwsh p call args d log).asked = some (Escalation.question call "workspace-write" why) ∧
      RootIssued hash (atPair grantCall session root :: grants) root ∧
      Issued hash (atPair grantCall session root :: grants) (session,root) cap ∧
      workspace hash root ≠ cap.sid ∧ native.newToken = some req.token ∧ native.lowSet = true ∧
      native.daclSet = true ∧ req.flags = 4 ∧ req.cwd = job.cwd ∧
      req.line = commandLine (managedChild runner hash root cap.dir cmd.pwshExe (inner "win32" cmd).tail) := by
  let h := ShellProfiles.host (resources base hash grants grantCall) "win32" probe
  change (tool h p call args d log cmd (after h none shells) time).spawn = some sp at sent
  cases out : (Escalation.fromHistory (family h.platform) p call args d log).output with
  | none => simp [tool,out] at sent
  | some approved =>
    have prepared : (ShellLaunch.prepared h approved cmd (after h none shells) time).spawn = some sp := by
      simpa [tool,out] using sent
    have mode := (prepared_mode _ _ _ _ _ _ prepared).symm.trans delivered
    have changed : approved.mode ≠ (Escalation.savedFor call log).mode.getD p.mode := by simp [mode,standing]
    obtain ⟨why,target,reason,nonblank,_,auth,asked,rootEq,_,sessionEq⟩ :=
      Escalation.changed_requires_approval (family h.platform)
        {p with mode := (Escalation.savedFor call log).mode.getD p.mode} call args
        {d with policy := (Escalation.savedFor call log).policy.getD d.policy} approved out changed
    obtain ⟨cap,root,temp,distinct,reach⟩ := stock_dispatch_iff base hash grants grantCall probe shells
      approved session cmd time sp runner g native job mode (sessionEq.trans sessionId) prepared
    obtain ⟨_,_,_,_,token,_,low,_,acl,_,_,_,_,line,cwd,flags⟩ := (reach req).mp created
    change approved.workspaceRoot = p.workspaceRoot at rootEq
    rw [rootEq] at root temp distinct line
    exact ⟨why,cap,mode ▸ target,reason,nonblank,auth,mode ▸ asked,root,temp,distinct,token,low,acl,flags,cwd,line⟩

end HarnessSecurity.WindowsNative
