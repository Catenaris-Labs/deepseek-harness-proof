import PiBuiltinDispatch
import PiPowerShellSource

namespace HarnessSecurity.PiPowerShellAuthority
open PiInvocation PiStockSession PiPowerShellSource

inductive Event
  | whereExe (name : String)
  | access (path : String)
  | cwdAccess (path : String)
  | spawn (request : PiShellAuthority.Request)
  deriving DecidableEq, BEq, Repr

/-- whereFirst is the trimmed first line of a successful 'where' response.
    join and basenameLower are Node's win32 path primitives. -/
structure System where
  windows : Bool
  whereFirst : String → Option String
  env : String → String
  join : String → List String → String
  accessible : String → Bool
  basenameLower : String → String

def probe (os : System) (p : String) : List Event × Option String :=
  ([.access p], if os.accessible p then some p else none)

def attempt (os : System) : Candidate → List Event × Option String
  | .path name =>
    match os.whereFirst name with
    | some p => if p.isEmpty then ([.whereExe name], none) else
        let (trace, selected) := probe os p
        (.whereExe name :: trace, selected)
    | none => ([.whereExe name], none)
  | .installed key parts =>
    let dir := os.env key
    if dir.isEmpty then ([], none) else probe os (os.join dir parts)

def search (os : System) : List Candidate → List Event × Option String
  | [] => ([], none)
  | c :: rest =>
    let (first, found) := attempt os c
    match found with
    | some p => (first, some p)
    | none =>
      let (later, result) := search os rest
      (first ++ later, result)

theorem selected_after_failed_predecessors (os : System) (cs : List Candidate) (p : String)
    (selected : (search os cs).2 = some p) :
    ∃ before c after, cs = before ++ c :: after ∧
      (∀ b ∈ before, (attempt os b).2 = none) ∧ (attempt os c).2 = some p ∧
      (search os cs).1 = before.flatMap (fun b => (attempt os b).1) ++ (attempt os c).1 := by
  induction cs with
  | nil => cases selected
  | cons head tail ih =>
    cases hit : (attempt os head).2 with
    | some f =>
      have same : f = p := by simpa [search, hit] using selected
      exact ⟨[], head, tail, rfl, by simp, same ▸ hit, by simp [search,hit]⟩
    | none =>
      have next : (search os tail).2 = some p := by simpa [search,hit] using selected
      obtain ⟨prev,c,after,split,absent,found,trace⟩ := ih next
      exact ⟨head :: prev, c, after, by simp [split], by simpa [hit] using absent,
        found, by simp [search, hit, trace, List.append_assoc]⟩

def payload (os : System) (exe cmd : String) :=
  utf8 ++ cmd ++ (if os.basenameLower exe == "powershell.exe" && !cmd.endsWith "`" then legacySuffix else "")

def spawnRequest (os : System) (image dir cmd : String) : PiShellAuthority.Request :=
  ⟨image, flags ++ [payload os image cmd], dir, none, false⟩

/-- The PowerShell resolver runs before the shared shell backend validates
    timeout and samples the abort signal. Its own probes can already have occurred. -/
def run (os : System) (dir cmd : String) (entered timeoutOK aborted cwdOK : Bool) : List Event :=
  if entered && os.windows then
    let (probes, image) := search os candidates
    probes ++ (match image with
      | none => []
      | some exe => if timeoutOK && !aborted then [.cwdAccess dir] ++
          (if cwdOK then [.spawn (spawnRequest os exe dir cmd)] else []) else [])
  else []

private theorem probe_no_spawn (os : System) (c : Candidate) (r : PiShellAuthority.Request) :
    Event.spawn r ∉ (attempt os c).1 := by
  cases c with
  | path n =>
    cases first : os.whereFirst n with
    | none => simp [attempt,first]
    | some p => by_cases emp : p.isEmpty = true <;> simp [attempt,first,emp,probe]
  | installed key ps =>
    by_cases emp : (os.env key).isEmpty = true <;> simp [attempt,emp,probe]

private theorem search_no_spawn (os : System) (cs : List Candidate) (r : PiShellAuthority.Request) :
    Event.spawn r ∉ (search os cs).1 := by
  induction cs with
  | nil => simp [search]
  | cons c rest ih =>
    cases hit : (attempt os c).2 <;> simp [search, hit, probe_no_spawn, ih]

theorem spawn_iff (os : System) (dir cmd : String) (entered timeoutOK aborted cwdOK : Bool)
    (r : PiShellAuthority.Request) :
    .spawn r ∈ run os dir cmd entered timeoutOK aborted cwdOK ↔
      entered = true ∧ os.windows = true ∧ timeoutOK = true ∧ aborted = false ∧ cwdOK = true ∧
      ∃ exe, (search os candidates).2 = some exe ∧ r = spawnRequest os exe dir cmd := by
  cases image : (search os candidates).2 <;>
    cases entered <;> cases platform : os.windows <;> cases timeoutOK <;> cases aborted <;> cases cwdOK <;>
    simp [run, platform, image, search_no_spawn]

def definition (s : Session) : Tool :=
  ⟨"powershell",s.definition "createPowerShellToolDefinition",s.schema "createPowerShellToolDefinition"⟩

theorem factory (s : Session) :
    (base s).reverse.find? (fun u => u.name == (definition s).name) = some (definition s) := rfl

def body (os : System) (s : Session) (h : Host) (args : Nat) :=
  run os s.cwd (h.command args) (h.contextLive && h.launch.beforeExec)
    h.launch.timeoutOK h.launch.abortedAtExec h.launch.cwdAccessible

theorem invocation_resource (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (os : System) (event : Event)
    (seen : event ∈ PiBuiltinDispatch.requests "powershell" extra (body os s h)
      (observe cfg s extra o c g codec ready h)) :
    ∃ e, (observe cfg s extra o c g codec ready h).entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s extra o c g codec e (definition s) ∧ event ∈ body os s h e.args :=
  PiBuiltinDispatch.request_authority _ _ _ _ _ _ _ _ _ _ (factory s) _ _ seen

/-- One witness connects the accepted file branch, registry and final hook to
    the actual Windows resolver and argv submitted for the validated object. -/
theorem resumed_spawn (cfg : Config) (s : Session) (extra : List Tool)
    (initial : List String) (newActive : String → Bool) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Lean.Json) (uuid : Nat → String) (fuel : Nat)
    (route : PiRestoredResources.Route) (c : Call) (g : Gates) (codec : Codec) (ready : Bool)
    (h : Host) (os : System) (out : Outcome) (r : PiShellAuthority.Request)
    (restored : PiRestoredResources.resume cfg s extra newActive initial parts present nonempty fresh
      uuid fuel route c g codec ready h = some out)
    (seen : Event.spawn r ∈ PiBuiltinDispatch.requests "powershell" extra (body os s h) out) :
    ∃ disk back e exe, PiRestoredResources.opened parts present nonempty fresh uuid = some disk ∧
      PiRestoredResources.branch disk fuel = some back ∧ out.entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s extra (PiRestoredResources.origin
        (PiRestoredResources.policy cfg s extra newActive) initial back.reverse route) c g codec e (definition s) ∧
      os.windows = true ∧ h.launch.timeoutOK = true ∧ h.launch.abortedAtExec = false ∧
      h.launch.cwdAccessible = true ∧ (search os candidates).2 = some exe ∧
      r = spawnRequest os exe s.cwd (h.command e.args) := by
  obtain ⟨disk,back,e,file,walk,entry,cert,trace⟩ := PiBuiltinDispatch.resumed_request_authority
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (factory s) _ _ _ restored seen
  obtain ⟨_,win,timeout,signal,dir,exe,selected,request⟩ := (spawn_iff ..).mp trace
  exact ⟨disk,back,e,exe,file,walk,entry,cert,win,timeout,signal,dir,selected,request⟩

end HarnessSecurity.PiPowerShellAuthority
