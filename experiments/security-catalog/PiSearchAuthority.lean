import PiBuiltinDispatch
import PiSearchSource

namespace HarnessSecurity.PiSearchAuthority
open PiStockSession PiSearchSource PiInvocation

inductive ToolKind | grep | find deriving DecidableEq, Repr

def ToolKind.name : ToolKind → String | .grep => "grep" | .find => "find"
def ToolKind.bin : ToolKind → String | .grep => "rg" | .find => "fd"
def ToolKind.aliases : ToolKind → List String | .grep => rgAliases | .find => fdAliases
def definition (s : Session) (k : ToolKind) : Tool :=
  let factory := match k with | .grep => "createGrepToolDefinition" | .find => "createFindToolDefinition"
  ⟨k.name,s.definition factory,s.schema factory⟩

theorem lookup (s : Session) (k : ToolKind) :
    (base s).reverse.find? (fun t => t.name == (definition s k).name) = some (definition s k) := by cases k <;> rfl

structure ProcessRequest where
  image : String
  argv : List String
  /-- none means inherit the Pi process's current directory. -/
  cwd : Option String
  deriving DecidableEq, BEq, Repr

inductive Event
  | cachedFile (path : String)
  | versionProbe (image : String)
  | install (binary : String)
  | gitAccess (path : String)
  | stat (path : String)
  | spawn (r : ProcessRequest)
  deriving DecidableEq, BEq, Repr

structure System where
  join : String → String → String
  binDir : String
  installDir : String
  windows : Bool
  existsFile : String → Bool
  /-- spawnSync returned without an error property, independent of exit status. -/
  versionOK : String → Bool
  /-- Conditions for entering downloadTool: online, non-Android, supported target. -/
  mayDownload : Bool
  installOK : Bool
  gitExists : String → Bool
  statDirectory : String → Option Bool
  lowerJS : String → String

def versionProbes (ok : String → Bool) : List String → List Event × Option String
  | [] => ([],none)
  | a :: rest => if ok a then ([.versionProbe a],some a) else
      let (later,result) := versionProbes ok rest
      (.versionProbe a :: later,result)

def binPath (os : System) (k : ToolKind) (dir : String) :=
  os.join dir (k.bin ++ (if os.windows then ".exe" else ""))

def ensure (os : System) (k : ToolKind) : List Event × Option String :=
  let cached := binPath os k os.binDir
  if os.existsFile cached then ([.cachedFile cached], some cached) else
    let (probes,result) := versionProbes os.versionOK k.aliases
    match result with
    | some exe => (.cachedFile cached :: probes,some exe)
    | none => if os.mayDownload then (.cachedFile cached :: probes ++ [.install k.bin],
        if os.installOK then some (binPath os k os.installDir) else none)
      else (.cachedFile cached :: probes,none)

theorem probe_choice (ok : String → Bool) (names : List String) (exe : String)
    (hit : (versionProbes ok names).2 = some exe) : names.find? ok = some exe := by
  induction names with
  | nil => cases hit
  | cons a rest ih => cases h : ok a <;> simp_all [versionProbes]

theorem image_origin (os : System) (k : ToolKind) (exe : String) (hit : (ensure os k).2 = some exe) :
    (os.existsFile (binPath os k os.binDir) = true ∧ exe = binPath os k os.binDir) ∨
    (os.existsFile (binPath os k os.binDir) = false ∧
      (k.aliases.find? os.versionOK = some exe ∨
       (os.mayDownload = true ∧ os.installOK = true ∧ exe = binPath os k os.installDir))) := by
  cases cached : os.existsFile (binPath os k os.binDir)
  · cases sel : (versionProbes os.versionOK k.aliases).2 with
    | some p =>
      have same : p = exe := by simpa [ensure,cached,sel] using hit
      exact Or.inr ⟨rfl,Or.inl (same ▸ probe_choice _ _ _ sel)⟩
    | none =>
      cases d : os.mayDownload <;> cases ok : os.installOK <;> simp_all [ensure]
  · simp_all [ensure]

def unprefix : List Char → List Char
  | '.' :: '/' :: rest => unprefix rest
  | rest => rest

def stripDot (s : String) := String.ofList (unprefix s.toList)

def glob (s : String) :=
  if s.startsWith "!" then "!" ++ stripDot (s.drop 1).toString else stripDot s

def escapeRoot (root : String) : String :=
  let trimmed := (root.toList.reverse.dropWhile (· == '/')).reverse
  String.ofList (trimmed.flatMap fun c => if ['\\','*','?','[',']','{','}'].contains c then ['\\',c] else [c])

structure Args where
  path : String
  pattern : String
  glob : String
  ignoreCase : Bool
  literal : Bool
  /-- Values after the stock JS numeric conversions. The fd operand includes
      the extra result and uses JS String(number) including exponent notation. -/
  contextCount : Nat
  fdLimitText : String

def operands (paths : PiStockWrite.Paths) (os : System) (k : ToolKind) (a : Args) (root : String)
    (directory repo : Bool) : Operands :=
  let pat := if k = .find then stripDot (if os.windows then a.pattern.replace "\\" "/" else a.pattern) else a.pattern
  let pathPattern := pat.contains "/"
  ⟨root,pat,a.glob,glob a.glob,a.contextCount,a.fdLimitText,directory,
    if k = .grep then a.ignoreCase else pat == os.lowerJS pat,a.literal,repo,pathPattern,
    pathPattern && !paths.isAbsolute pat,os.windows && pathPattern,escapeRoot root⟩

def gitWalk (os : System) (parent : String → String) (dir : String) : Nat → List Event × Option Bool
  | 0 => ([],none)
  | n+1 =>
    let p := os.join dir ".git"
    if os.gitExists p then ([.gitAccess p],some true)
    else if parent dir == dir then ([.gitAccess p],some false)
    else let (later,result) := gitWalk os parent (parent dir) n
         (.gitAccess p :: later,result)

structure Timing where
  atEntryAbort : Bool
  afterEnsureAbort : Bool
  beforeFdAbort : Bool
  matcherOK : Bool

def target (s : Session) (paths : PiStockWrite.Paths) (a : Args) :=
  PiStockWrite.target paths s.cwd s.cwd ⟨if a.path.isEmpty then "." else a.path,""⟩

/-- Observe process submissions, including those that later return an error.
    fd resolves the root before finding the executable; rg does so afterwards. -/
def run (s : Session) (paths : PiStockWrite.Paths) (os : System) (k : ToolKind) (a : Args)
    (timing : Timing) (fuel : Nat) (live : Bool) : List Event :=
  if !live || timing.atEntryAbort then [] else
    let root := target s paths a
    let (setup,exe) := ensure os k
    match k with
    | .grep => setup ++ (exe.toList.flatMap fun image => root.toList.flatMap fun dir =>
        .stat dir :: ((os.statDirectory dir).toList.map fun directory =>
          .spawn ⟨image,grepArgv (operands paths os .grep a dir directory false),if directory then some dir else none⟩))
    | .find => root.toList.flatMap fun dir => setup ++ (exe.toList.flatMap fun image =>
        if timing.afterEnsureAbort then [] else
          let (probes,repo) := gitWalk os paths.dirname dir fuel
          probes ++ (repo.toList.flatMap fun inside =>
            let x := operands paths os .find a dir false inside
            if timing.beforeFdAbort || (x.winMatcher && !timing.matcherOK) then [] else
              [.spawn ⟨image,findArgv x,none⟩]))

private theorem probe_no_spawn (ok : String → Bool) (names : List String) (r : ProcessRequest) :
    Event.spawn r ∉ (versionProbes ok names).1 := by
  induction names with
  | nil => simp [versionProbes]
  | cons a rest ih => cases h : ok a <;> simp [versionProbes,h,ih]

private theorem ensure_no_spawn (os : System) (k : ToolKind) (r : ProcessRequest) :
    Event.spawn r ∉ (ensure os k).1 := by
  cases cache : os.existsFile (binPath os k os.binDir) <;>
    cases selected : (versionProbes os.versionOK k.aliases).2 <;>
    cases available : os.mayDownload <;> simp [ensure,cache,selected,available,probe_no_spawn]

private theorem walk_no_spawn (os : System) (parent : String → String) (dir : String)
    (fuel : Nat) (r : ProcessRequest) : Event.spawn r ∉ (gitWalk os parent dir fuel).1 := by
  induction fuel generalizing dir with
  | zero => simp [gitWalk]
  | succ n ih =>
    cases git : os.gitExists (os.join dir ".git") <;> by_cases root : parent dir = dir <;>
      simp [gitWalk,git,root,ih]

theorem grep_spawn_iff (s : Session) (paths : PiStockWrite.Paths) (os : System) (a : Args)
    (t : Timing) (fuel : Nat) (live : Bool) (r : ProcessRequest) :
    Event.spawn r ∈ run s paths os .grep a t fuel live ↔
      live = true ∧ t.atEntryAbort = false ∧ ∃ exe dir isDir,
      (ensure os .grep).2 = some exe ∧ target s paths a = some dir ∧
      os.statDirectory dir = some isDir ∧
      r = ⟨exe,grepArgv (operands paths os .grep a dir isDir false),if isDir then some dir else none⟩ := by
  cases live <;> cases stop : t.atEntryAbort <;> simp [run,stop,ensure_no_spawn]
  grind

theorem find_spawn_iff (s : Session) (paths : PiStockWrite.Paths) (os : System) (a : Args)
    (t : Timing) (fuel : Nat) (live : Bool) (r : ProcessRequest) :
    Event.spawn r ∈ run s paths os .find a t fuel live ↔
      live = true ∧ t.atEntryAbort = false ∧ t.afterEnsureAbort = false ∧ t.beforeFdAbort = false ∧
      ∃ exe dir repo, target s paths a = some dir ∧ (ensure os .find).2 = some exe ∧
        (gitWalk os paths.dirname dir fuel).2 = some repo ∧
        let x := operands paths os .find a dir false repo
        (x.winMatcher = true → t.matcherOK = true) ∧ r = ⟨exe,findArgv x,none⟩ := by
  cases live <;> cases stop : t.atEntryAbort <;> cases mid : t.afterEnsureAbort <;>
    cases late : t.beforeFdAbort <;> simp [run,stop,mid,late,ensure_no_spawn,walk_no_spawn]
  constructor
  · rintro ⟨dir,root,exe,image,result⟩
    exact ⟨exe,dir,root,image,result⟩
  · rintro ⟨exe,dir,root,image,result⟩
    exact ⟨dir,root,exe,image,result⟩

def body (s : Session) (h : Host) (os : System) (k : ToolKind) (fields : Nat → Args)
    (timing : Timing) (fuel key : Nat) := run s h.paths os k (fields key) timing fuel h.contextLive

theorem invocation_resource (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (os : System) (k : ToolKind)
    (fields : Nat → Args) (timing : Timing) (fuel : Nat) (event : Event)
    (seen : event ∈ PiBuiltinDispatch.requests (definition s k).name extra (body s h os k fields timing fuel)
      (observe cfg s extra o c g codec ready h)) :
    ∃ e, (observe cfg s extra o c g codec ready h).entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s extra o c g codec e (definition s k) ∧
      event ∈ run s h.paths os k (fields e.args) timing fuel h.contextLive :=
  PiBuiltinDispatch.request_authority _ _ _ _ _ _ _ _ _ _ (lookup s k) _ _ seen

/-- From a restored JSONL branch through the actual selected stock factory to
    a search process. Scope the statement to the search submission itself. -/
theorem resumed_process (cfg : Config) (s : Session) (extra : List Tool)
    (initial : List String) (newActive : String → Bool) (parts : List (List Char))
    (present nonempty : Bool) (fresh : Lean.Json) (uuid : Nat → String) (fuel : Nat)
    (route : PiRestoredResources.Route) (c : Call) (g : Gates) (codec : Codec) (ready : Bool)
    (h : Host) (os : System) (k : ToolKind) (fields : Nat → Args) (timing : Timing) (depth : Nat)
    (out : Outcome) (r : ProcessRequest) (restored : PiRestoredResources.resume cfg s extra newActive
      initial parts present nonempty fresh uuid fuel route c g codec ready h = some out)
    (seen : Event.spawn r ∈ PiBuiltinDispatch.requests (definition s k).name extra
      (body s h os k fields timing depth) out) :
    ∃ disk back e dir, PiRestoredResources.opened parts present nonempty fresh uuid = some disk ∧
      PiRestoredResources.branch disk fuel = some back ∧ out.entry = some e ∧
      PiBuiltinDispatch.Authorized cfg s extra (PiRestoredResources.origin
        (PiRestoredResources.policy cfg s extra newActive) initial back.reverse route) c g codec e (definition s k) ∧
      (ensure os k).2 = some r.image ∧ target s h.paths (fields e.args) = some dir ∧
      match k with
      | .grep => ∃ isDir, os.statDirectory dir = some isDir ∧
          r.argv = grepArgv (operands h.paths os .grep (fields e.args) dir isDir false) ∧
          r.cwd = (if isDir then some dir else none)
      | .find => ∃ repo, (gitWalk os h.paths.dirname dir depth).2 = some repo ∧
          r.argv = findArgv (operands h.paths os .find (fields e.args) dir false repo) ∧ r.cwd = none := by
  obtain ⟨disk,back,e,file,walk,entry,cert,trace⟩ := PiBuiltinDispatch.resumed_request_authority
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (lookup s k) _ _ _ restored seen
  cases k with
  | grep =>
    obtain ⟨_,_,exe,dir,isDir,found,resolved,checked,rfl⟩ := (grep_spawn_iff ..).mp trace
    exact ⟨disk,back,e,dir,file,walk,entry,cert,found,resolved,isDir,checked,rfl,rfl⟩
  | find =>
    obtain ⟨_,_,_,_,exe,dir,repo,resolved,found,checked,_,rfl⟩ := (find_spawn_iff ..).mp trace
    exact ⟨disk,back,e,dir,file,walk,entry,cert,found,resolved,repo,checked,rfl,rfl⟩

end HarnessSecurity.PiSearchAuthority
