import WindowsGrant
import WindowsRunnerData
import «WindowsRunnerProgram.types»

namespace HarnessSecurity.WindowsRunner
open WindowsGrant WindowsRunnerData

structure Options where
  root : Option String := none
  temp : Option String := none
  mode : Option String := none
  workSid : Option String := none
  tempSid : Option String := none
  deriving BEq, Repr

def set (o : Options) (f : Field) (s : String) := match f with
  | .workspace => {o with root := some s}
  | .temp => {o with temp := some s}
  | .mode => {o with mode := some s}
  | .writeSid => {o with workSid := some s}
  | .parsedTempWriteSid => {o with tempSid := some s}

structure Parsed where
  root : String
  temp : String
  mode : String
  workSid : Option String
  tempSid : Option String
  command : String
  args : List String
  deriving BEq, Repr

def finish (o : Options) (argv : List String) : Option Parsed := do
  let root ← o.root
  let temp ← o.temp
  let mode ← o.mode
  guard (!Pure.aclUnknown mode)
  let command :: args := argv | none
  return ⟨root,temp,mode,o.workSid,o.tempSid,command,args⟩

def parse (o : Options) : List String → Option Parsed
  | [] => none
  | flag :: rest => if flag = "--" then finish o rest else
    match rest with
    | [] => none
    | val :: xs => (field flag).bind fun f => parse (set o f val) xs

structure Host where
  directory : String → Bool
  outside : String → String → Bool
  /-- win32() and the console-control registration have succeeded. -/
  console : Bool
  newDir : String → Option String
  /-- Construction and initialization of AclSandbox both returned normally. -/
  init : Bool
  setTMP : Bool
  setTEMP : Bool
  pipe : Bool

structure Config where
  writable : List String
  tempDir : Option String
  mode : String
  workSid : Option String
  tempSid : Option String
  manageDacls : Bool
  deriving BEq, Repr

structure Child where
  config : Config
  command : String
  args : List String
  pipe : Bool
  deriving BEq, Repr

def config (h : Host) (hash : Hash) (p : Parsed) : Option Config := do
  let managed := Pure.aclManaged p.workSid.isSome p.tempSid.isSome
  guard (h.directory p.root && h.directory p.temp)
  guard (!Pure.aclReadReject p.mode managed && !Pure.aclPartial p.mode p.workSid.isNone p.tempSid.isNone)
  if p.mode = "workspace-write" then
    guard (h.outside p.root p.temp && h.console)
    let dir ← if managed then some p.temp else h.newDir p.temp
    let ws := workspace hash p.root
    let ts := temporary hash dir
    guard (!managed || (p.workSid == some ws && p.tempSid == some ts))
    return ⟨[p.root],some dir,p.mode,some ws,some ts,!managed⟩
  guard h.console
  return ⟨[],none,p.mode,none,none,!managed⟩

/-- Observation at the call to AclSandbox.spawn, after both environment writes. -/
def run (h : Host) (hash : Hash) (argv : List String) : Option Child := do
  let p ← parse {} argv
  let cfg ← config h hash p
  guard (h.init && (!cfg.tempDir.isSome || (h.setTMP && h.setTEMP)))
  return ⟨cfg,p.command,p.args,h.pipe⟩

def ready (h : Host) (root dir : String) :=
  h.directory root && h.directory dir && h.outside root dir && h.console && h.init && h.setTMP && h.setTEMP

def managedChild (h : Host) (hash : Hash) (root dir command : String) (args : List String) : Child :=
  ⟨⟨[root],some dir,"workspace-write",some (workspace hash root),some (temporary hash dir),false⟩,
    command,args,h.pipe⟩

theorem managed_argv (h : Host) (hash : Hash) (root dir w t command : String) (args : List String) :
    run h hash (ShellProfileData.winGrant root dir "workspace-write" w t ++ ["--",command] ++ args) =
      if ready h root dir && (w == workspace hash root && t == temporary hash dir)
      then some (managedChild h hash root dir command args) else none := by
  have parse_ok : parse {} (ShellProfileData.winGrant root dir "workspace-write" w t ++ ["--",command] ++ args) =
      some ⟨root,dir,"workspace-write",some w,some t,command,args⟩ := rfl
  unfold run
  rw [parse_ok]
  by_cases ok : (ready h root dir && (w == workspace hash root && t == temporary hash dir)) = true
  · simp [ready] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,x,y⟩ := ok
    simp [config,managedChild,ready,Pure.aclManaged,Pure.aclPartial,Pure.aclReadReject,a,b,c,d,e,f,g,x,y]
  · simp only [ok]
    simp [ready] at ok
    simp [config,Pure.aclManaged,Pure.aclPartial,Pure.aclReadReject,guard]
    split <;> simp_all
    split <;> simp_all
    split <;> simp_all

theorem readonly_argv (h : Host) (hash : Hash) (root dir command : String) (args : List String) :
    run h hash (ShellProfileData.winBasic root dir "read-only" ++ ["--",command] ++ args) =
      if h.directory root && h.directory dir && h.console && h.init then
        some ⟨⟨[],none,"read-only",none,none,true⟩,command,args,h.pipe⟩ else none := by
  have parse_ok : parse {} (ShellProfileData.winBasic root dir "read-only" ++ ["--",command] ++ args) =
      some ⟨root,dir,"read-only",none,none,command,args⟩ := rfl
  unfold run
  rw [parse_ok]
  cases a : h.directory root <;> cases b : h.directory dir <;> cases c : h.console <;> cases d : h.init <;>
    simp [config,Pure.aclManaged,Pure.aclPartial,Pure.aclReadReject,a,b,c]

/-- With no provider-owned SIDs the runner provisions its own private child
of the supplied temp parent and asks AclSandbox to manage the grants. -/
theorem runner_owned_argv (h : Host) (hash : Hash) (root parent dir command : String) (args : List String)
    (allowed : ready h root parent = true) (fresh : h.newDir parent = some dir) :
    run h hash (ShellProfileData.winBasic root parent "workspace-write" ++ ["--",command] ++ args) =
      some ⟨⟨[root],some dir,"workspace-write",some (workspace hash root),some (temporary hash dir),true⟩,
        command,args,h.pipe⟩ := by
  have parsed : parse {} (ShellProfileData.winBasic root parent "workspace-write" ++ ["--",command] ++ args) =
      some ⟨root,parent,"workspace-write",none,none,command,args⟩ := rfl
  unfold run
  rw [parsed]
  simp [ready] at allowed
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := allowed
  simp [config,Pure.aclManaged,Pure.aclPartial,Pure.aclReadReject,a,b,c,d,e,f,g,fresh]

open ShellLaunch in
theorem stock_to_child (base : ShellProfiles.Resources) (hash : Hash) (grants : List Call) (c : Call)
    (probe : Probe) (shells : List Invocation) (p : Escalation.Policy) (session : String) (cmd : Command)
    (time : Timing) (sp : Spawn) (runner : WindowsRunner.Host)
    (mode : p.mode = "workspace-write") (sid : p.sessionId = some session)
    (sent : let h := ShellProfiles.host (resources base hash grants c) "win32" probe
      (prepared h p cmd (after h none shells) time).spawn = some sp) :
    let root := base.fs.canonical p.workspaceRoot
    let call := atPair c session root
    ∃ cap, RootIssued hash (call :: grants) root ∧ Issued hash (call :: grants) (session,root) cap ∧ workspace hash root ≠ cap.sid ∧
      run runner hash (sp.argv.drop base.windowsExe.length) =
        if ready runner root cap.dir then
          some (managedChild runner hash root cap.dir cmd.pwshExe (inner "win32" cmd).tail)
        else none := by
  obtain ⟨cap,_,_,work,issued,ident,distinct,argv,_⟩ :=
    windows_handoff base hash grants c probe shells p session cmd time sp mode sid sent
  refine ⟨cap,work,issued,distinct,?_⟩
  rw [argv,mode,ident]
  simp only [List.append_assoc,List.drop_left]
  change run runner hash (ShellProfileData.winGrant _ _ "workspace-write" _ _ ++ ["--",cmd.pwshExe] ++
    (inner "win32" cmd).tail) = _
  rw [managed_argv]
  simp

end HarnessSecurity.WindowsRunner
