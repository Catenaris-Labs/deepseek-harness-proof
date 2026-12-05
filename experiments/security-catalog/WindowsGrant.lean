import ShellProfiles
import WindowsGrantData
import «WindowsGrantProgram.types»

namespace HarnessSecurity.WindowsGrant
open WindowsGrantData

/-- Node SHA-256 supplies the digest. The proofs below hold for every hash,
including a function that returns the same digest for every input. -/
abbrev Hash := ByteArray → ByteArray

def wordLE (digest : ByteArray) (offset : Nat) : Nat :=
  let byte := fun i => (digest.data[offset + i]?.getD 0).toNat
  byte 0 + 256 * (byte 1 + 256 * (byte 2 + 256 * byte 3))

def subauthority (word : Nat) := (Pure.sidSubauthority word).toNat

theorem subauthority_bounds (n : Nat) : 1 ≤ subauthority n ∧ subauthority n < 2^30 := by
  have e : subauthority n = n % 1073741823 + 1 := by
    unfold subauthority Pure.sidSubauthority
    change (((n : Int).tmod ((1073741823 : Nat) : Int)) + 1).toNat = _
    rw [← Int.ofNat_tmod n 1073741823]
    rfl
  rw [e]
  have := Nat.mod_lt n (by decide : 0 < 1073741823)
  omega

def format (render : String → String → String) (digest : ByteArray) : String :=
  render (toString (subauthority (wordLE digest firstOffset)))
    (toString (subauthority (wordLE digest secondOffset)))

def workspace (hash : Hash) (root : String) := format workText (hash root.toUTF8)
def temporary (hash : Hash) (dir : String) := format tempText (hash (tempTag ++ dir.toUTF8))

private theorem decimal_separators (n : Nat) : (toString n).toList.count '-' = 0 := by
  rw [Nat.toString_eq_ofList_toDigits,String.toList_ofList,List.count_eq_zero]
  intro mem
  have bad := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide) mem
  contradiction

theorem separate (hash : Hash) (root dir : String) : workspace hash root ≠ temporary hash dir := by
  intro eq
  have counts := congrArg (fun s : String => s.toList.count '-') eq
  simp only [workspace,temporary,format,workText,tempText,String.toList_append,List.count_append,
    decimal_separators] at counts
  contradiction

structure Capability where
  dir : String
  sid : String
  deriving BEq, DecidableEq, Repr

abbrev Key := String × String
structure Cache where
  workspaces : List String := []
  /-- Ordered-pair abstraction of JSON.stringify([String(sessionId), workspaceRoot]). -/
  temps : List (Key × Capability) := []
  deriving BEq, Repr

structure Call where
  session : String
  root : String
  /-- True only for a successful check reporting the system temp outside the workspace. -/
  outside : Bool
  workCreate : Bool
  workAdd : Bool
  newDir : Option String
  tempCreate : Bool
  tempAdd : Bool
  deriving Repr

def Call.key (c : Call) : Key := (c.session,c.root)

structure Result where
  cache : Cache
  value : Option Capability
  deriving BEq, Repr

def ensureWorkspace (c : Call) (s : Cache) : Option Cache := do
  guard c.outside
  if c.root ∈ s.workspaces then return s
  guard (c.workCreate && c.workAdd)
  return {s with workspaces := c.root :: s.workspaces}

def provision (hash : Hash) (c : Call) : Option Capability := do
  let dir ← c.newDir
  guard (c.tempCreate && c.tempAdd)
  return ⟨dir,temporary hash dir⟩

def materialize (hash : Hash) (c : Call) (cache : Cache) : Result :=
  match ensureWorkspace c cache with
  | none => ⟨cache,none⟩
  | some s =>
    match s.temps.lookup c.key with
    | some cap => ⟨s,some cap⟩
    | none =>
      match provision hash c with
      | none => ⟨s,none⟩
      | some cap => ⟨{s with temps := (c.key,cap) :: s.temps},some cap⟩

theorem outside_required (hash : Hash) (c : Call) (s : Cache) (blocked : c.outside = false) :
    materialize hash c s = ⟨s,none⟩ := by simp [materialize,ensureWorkspace,blocked]

private theorem ensure_facts (c : Call) (s t : Cache) (ok : ensureWorkspace c s = some t) :
    t.temps = s.temps ∧ c.root ∈ t.workspaces ∧ c.outside = true := by
  by_cases outside : c.outside = true
  · by_cases old : c.root ∈ s.workspaces
    · simp [ensureWorkspace,outside,old] at ok
      subst t
      exact ⟨rfl,old,outside⟩
    · cases a : c.workCreate <;> cases b : c.workAdd <;> simp_all [ensureWorkspace]
      subst t
      simp
  · simp [ensureWorkspace,outside] at ok

theorem provision_iff (hash : Hash) (c : Call) (cap : Capability) :
    provision hash c = some cap ↔ c.newDir = some cap.dir ∧ c.tempCreate = true ∧
      c.tempAdd = true ∧ cap.sid = temporary hash cap.dir := by
  cases cap with
  | mk dir sid =>
    cases h : c.newDir <;> cases cr : c.tempCreate <;> cases a : c.tempAdd <;>
      simp [provision,h,cr,a,eq_comm]
    grind

def history (hash : Hash) : List Call → Cache
  | [] => {}
  | c :: past => (materialize hash c (history hash past)).cache

private theorem materialized_roots (hash : Hash) (c : Call) (s : Cache) :
    (materialize hash c s).cache.workspaces = ((ensureWorkspace c s).getD s).workspaces := by
  cases w : ensureWorkspace c s with
  | none => simp [materialize,w]
  | some t =>
    cases l : t.temps.lookup c.key with
    | some _ => simp [materialize,w,l]
    | none => cases v : provision hash c <;> simp [materialize,w,l,v]

def RootIssued (hash : Hash) (calls : List Call) (root : String) : Prop :=
  ∃ newer c older, calls = newer ++ c :: older ∧ c.root = root ∧
    root ∉ (history hash older).workspaces ∧ c.outside = true ∧ c.workCreate = true ∧ c.workAdd = true

theorem workspace_origin (hash : Hash) (past : List Call) (root : String)
    (stored : root ∈ (history hash past).workspaces) : RootIssued hash past root := by
  induction past with
  | nil => simp [history] at stored
  | cons c past ih =>
    let s := history hash past
    by_cases old : root ∈ s.workspaces
    · obtain ⟨newer,x,older,eq,facts⟩ := ih old
      exact ⟨c :: newer,x,older,by simp [eq],facts⟩
    · change root ∈ (materialize hash c s).cache.workspaces at stored
      rw [materialized_roots] at stored
      by_cases cached : c.root ∈ s.workspaces
      · cases h : c.outside <;> simp_all [ensureWorkspace]
      · cases h : c.outside <;> cases cr : c.workCreate <;> cases a : c.workAdd <;>
          simp [ensureWorkspace,h,cached,cr,a,old] at stored
        exact ⟨[],c,past,rfl,stored.symm,old,h,cr,a⟩

theorem workspace_on_return (hash : Hash) (past : List Call) (c : Call) (cap : Capability)
    (ok : (materialize hash c (history hash past)).value = some cap) :
    RootIssued hash (c :: past) c.root := by
  apply workspace_origin
  change c.root ∈ (materialize hash c (history hash past)).cache.workspaces
  rw [materialized_roots]
  cases w : ensureWorkspace c (history hash past) with
  | none => simp [materialize,w] at ok
  | some t => exact (ensure_facts _ _ _ w).2.1


/-- The actual earlier cache at the instant this grant was first published. -/
def Issued (hash : Hash) (calls : List Call) (key : Key) (cap : Capability) : Prop :=
  ∃ newer c older ready, calls = newer ++ c :: older ∧ c.key = key ∧
    ensureWorkspace c (history hash older) = some ready ∧ ready.temps.lookup key = none ∧
    provision hash c = some cap

private theorem issued_later (hash : Hash) (x : Call) (past : List Call) (key : Key) (cap : Capability)
    (issued : Issued hash past key cap) : Issued hash (x :: past) key cap := by
  obtain ⟨newer,c,older,ready,eq,facts⟩ := issued
  exact ⟨x :: newer,c,older,ready,by simp [eq],facts⟩

/-- Newest call first. A successful capability in the cache originated from a
successful temp creation and grant for the same session/workspace pair. -/
theorem cached_origin (hash : Hash) (past : List Call) (key : Key) (cap : Capability)
    (stored : (key,cap) ∈ (history hash past).temps) :
    Issued hash past key cap := by
  induction past with
  | nil => simp [history] at stored
  | cons c past ih =>
    let s := history hash past
    change (key,cap) ∈ (materialize hash c s).cache.temps at stored
    have old (mem : (key,cap) ∈ s.temps) : Issued hash (c :: past) key cap :=
      issued_later hash c past key cap (ih mem)
    cases ok : ensureWorkspace c s with
    | none => exact old (by simpa [materialize,ok] using stored)
    | some t =>
      have same := (ensure_facts c s t ok).1
      cases looked : t.temps.lookup c.key with
      | some v => exact old (same ▸ (by simpa only [materialize,ok,looked] using stored : (key,cap) ∈ t.temps))
      | none =>
        cases made : provision hash c with
        | none => exact old (same ▸ (by simpa only [materialize,ok,looked,made] using stored : (key,cap) ∈ t.temps))
        | some v =>
          have mem : (key,cap) = (c.key,v) ∨ (key,cap) ∈ s.temps := by
            simp only [materialize,ok,looked,made,List.mem_cons] at stored
            rwa [same] at stored
          rcases mem with eq | prev
          · cases eq
            exact ⟨[],c,past,t,rfl,rfl,ok,looked,made⟩
          · exact old prev

theorem returned_origin (hash : Hash) (past : List Call) (c : Call) (cap : Capability)
    (ok : (materialize hash c (history hash past)).value = some cap) :
    c.outside = true ∧ Issued hash (c :: past) c.key cap := by
  let s := history hash past
  change (materialize hash c s).value = some cap at ok
  cases work : ensureWorkspace c s with
  | none => simp [materialize,work] at ok
  | some t =>
    obtain ⟨same,_,outside⟩ := ensure_facts c s t work
    refine ⟨outside,?_⟩
    cases found : t.temps.lookup c.key with
    | some v =>
      simp [materialize,work,found] at ok
      subst v
      obtain ⟨before,after_,eq,_⟩ := List.lookup_eq_some_iff.mp found
      have mem : (c.key,cap) ∈ s.temps := by rw [← same,eq]; simp
      exact issued_later hash c past c.key cap (cached_origin hash past _ cap mem)
    | none =>
      cases made : provision hash c with
      | none => simp [materialize,work,found,made] at ok
      | some v =>
        simp [materialize,work,found,made] at ok
        subst v
        exact ⟨[],c,past,t,rfl,rfl,work,found,made⟩

def atPair (c : Call) (session root : String) : Call := {c with session,root}

def resources (base : ShellProfiles.Resources) (hash : Hash) (past : List Call) (c : Call) :
    ShellProfiles.Resources :=
  {base with workspaceSid := workspace hash, tempGrant := fun session root =>
    ((materialize hash (atPair c session root) (history hash past)).value).map (fun v => (v.dir,v.sid))}

open ShellLaunch in
theorem windows_handoff (base : ShellProfiles.Resources) (hash : Hash) (grants : List Call)
    (c : Call) (probe : Probe) (shells : List Invocation) (p : Escalation.Policy) (session : String)
    (cmd : Command) (time : Timing) (sp : Spawn) (mode : p.mode = "workspace-write")
    (sid : p.sessionId = some session)
    (sent : let h := ShellProfiles.host (resources base hash grants c) "win32" probe
      (prepared h p cmd (after h none shells) time).spawn = some sp) :
    let root := base.fs.canonical p.workspaceRoot
    let call := atPair c session root
    ∃ cap, (materialize hash call (history hash grants)).value = some cap ∧
      call.outside = true ∧ RootIssued hash (call :: grants) root ∧ Issued hash (call :: grants) (session,root) cap ∧
      cap.sid = temporary hash cap.dir ∧ workspace hash root ≠ cap.sid ∧
      sp.argv = base.windowsExe ++ ShellProfileData.winGrant root cap.dir p.mode (workspace hash root) cap.sid ++
        ["--"] ++ inner "win32" cmd ∧ sp.cwd = cmd.cwd := by
  let r := resources base hash grants c
  let h := ShellProfiles.host r "win32" probe
  let root := base.fs.canonical p.workspaceRoot
  let current := atPair c session root
  let effective := {p with workspaceRoot := root}
  obtain ⟨root',b,profile,platform,canonical,compiled,eq⟩ :=
    stock_confined_handoff h shells p cmd time sp (by simp [mode]) sent
  have same : root' = root := (Option.some.inj canonical).symm
  subst root'
  have runner : b.runner = "windows-acl" := by simpa [h,ShellProfiles.host,ShellLaunchData.chain] using platform
  cases b with
  | mk runnerName level =>
    change runnerName = "windows-acl" at runner
    subst runnerName
    change ShellProfiles.prefixFor r ⟨"windows-acl",level⟩ effective = some profile at compiled
    rw [ShellProfiles.windows_session_profile r effective session level mode sid] at compiled
    cases value : (materialize hash current (history hash grants)).value with
    | none =>
      change (Option.map _ (Option.map _ (materialize hash current (history hash grants)).value)) = some profile at compiled
      simp [value] at compiled
    | some cap =>
      have fromCap := returned_origin hash grants current cap value
      obtain ⟨_,x,_,_,_,_,_,_,made⟩ := fromCap.2
      have ident := ((provision_iff hash x cap).mp made).2.2.2
      refine ⟨cap,value,fromCap.1,workspace_on_return hash grants current cap value,fromCap.2,ident,ident ▸ separate hash root cap.dir,?_,?_⟩
      · have shape : base.windowsExe ++ ShellProfileData.winGrant root cap.dir p.mode (workspace hash root) cap.sid = profile := by
          change (Option.map _ (Option.map _ (materialize hash current (history hash grants)).value)) = some profile at compiled
          simpa [value,r,resources,effective,root,mode] using compiled
        simp [eq,← shape,h,ShellProfiles.host,List.append_assoc,root]
      · simp [eq]

end HarnessSecurity.WindowsGrant
