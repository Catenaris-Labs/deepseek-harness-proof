import ShellLaunch
import FileWrite
import ShellProfileData

namespace HarnessSecurity.ShellProfiles
open Escalation ShellLaunch ShellProfileData

structure Resources where
  fs : FileWrite.Host
  landExe : String
  seatExe : String
  windowsExe : List String
  landGrants : List String → List String → List String
  workspaceSid : String → String
  /-- ACL preparation receives the session id and the canonical workspace. -/
  tempGrant : String → String → Option (String × String)

def owned (fs : FileWrite.Host) (p : Policy) : Option (List String) := do
  if Pure.fwNoRoots p.mode then return []
  let extra ← (p.extra.getD []).mapM fs.additional
  return (fs.canonical p.workspaceRoot :: extra).eraseDups

def quote (path : String) :=
  "\"" ++ ((path.replace "\\" "\\\\").replace "\"" "\\\"") ++ "\""

def seatArgs (roots : List String) : List String :=
  let forms := seatBase quote
  let complete := if roots.isEmpty then forms else forms ++ [seatWrite (String.intercalate " " (roots.map (subpath ∘ quote)))]
  [seatFlag,String.intercalate " " complete]

def prefixFor (r : Resources) (b : Backend) (p : Policy) : Option (List String) := do
  match b.runner with
  | "bwrap" =>
    let args ← if p.mode = "workspace-write" then do
      let roots ← owned r.fs p
      pure (bwrapTemp ++ roots.flatMap bindRoot)
    else pure []
    return ["bwrap"] ++ bwrapBase ++ args
  | "landlock" =>
    let grants ← if p.mode = "workspace-write" then do
      let roots ← owned r.fs p
      pure (landAlways ++ [landTemp] ++ roots)
    else pure landAlways
    return r.landExe :: r.landGrants landRead grants
  | "seatbelt" =>
    let roots ← FileWrite.roots r.fs p
    return r.seatExe :: seatArgs roots
  | "windows-acl" =>
    match p.sessionId with
    | some session =>
      if p.mode ≠ "read-only" then
        let (temp,sid) ← r.tempGrant session p.workspaceRoot
        return r.windowsExe ++ winGrant p.workspaceRoot temp p.mode (r.workspaceSid p.workspaceRoot) sid
      return r.windowsExe ++ winBasic p.workspaceRoot r.fs.temp p.mode
    | none => return r.windowsExe ++ winBasic p.workspaceRoot r.fs.temp p.mode
  | _ => none

def host (r : Resources) (platform : String) (probe : Probe) : ShellLaunch.Host :=
  ⟨platform,probe,fun root => some (r.fs.canonical root), prefixFor r⟩

private theorem extracted_extra (xs ys : List String) (f : String → Option String) (x : String)
    (mapped : xs.mapM f = some ys) (mem : x ∈ ys) : ∃ y ∈ xs, f y = some x := by
  induction xs generalizing ys with
  | nil => simp at mapped; subst ys; simp at mem
  | cons a as ih =>
    cases v : f a with
    | none => simp [List.mapM_cons,v] at mapped
    | some u =>
      cases rest : as.mapM f with
      | none => simp [List.mapM_cons,v,rest] at mapped
      | some us =>
        simp [List.mapM_cons,v,rest] at mapped
        subst ys
        obtain eq | more := List.mem_cons.mp mem
        · exact ⟨a,by simp,by simpa [eq] using v⟩
        · obtain ⟨y,hy,hf⟩ := ih _ rest more
          exact ⟨y,List.mem_cons_of_mem _ hy,hf⟩

theorem owned_origin (fs : FileWrite.Host) (p : Policy) (roots : List String) (x : String)
    (ok : owned fs p = some roots) (mem : x ∈ roots) :
    p.mode = "workspace-write" ∧ (x = fs.canonical p.workspaceRoot ∨ ∃ y ∈ p.extra.getD [], fs.additional y = some x) := by
  by_cases mode : p.mode = "workspace-write"
  · cases extra : (p.extra.getD []).mapM fs.additional with
    | none => simp [owned,Pure.fwNoRoots,mode,extra] at ok
    | some ys =>
      simp [owned,Pure.fwNoRoots,mode,extra] at ok
      subst roots
      exact ⟨mode,(List.mem_cons.mp (List.mem_eraseDups.mp mem)).imp_right (extracted_extra _ _ _ _ extra)⟩
  · simp [owned,Pure.fwNoRoots,mode] at ok
    subst roots
    simp at mem

theorem read_only_profiles (r : Resources) (p : Policy) (level : String) (mode : p.mode = "read-only") :
    prefixFor r ⟨"bwrap",level⟩ p = some (["bwrap"] ++ bwrapBase) ∧
    prefixFor r ⟨"landlock",level⟩ p = some (r.landExe :: r.landGrants landRead landAlways) ∧
    prefixFor r ⟨"seatbelt",level⟩ p = some (r.seatExe :: seatArgs []) ∧
    prefixFor r ⟨"windows-acl",level⟩ p = some (r.windowsExe ++ winBasic p.workspaceRoot r.fs.temp "read-only") := by
  cases h : p.sessionId <;> simp [prefixFor,mode,h,FileWrite.roots,Pure.fwNoRoots]

/-- The Windows process runner deliberately draws its two SID values from
host capabilities and does not consume the in-process filesystem extra-root list. -/
theorem windows_session_profile (r : Resources) (p : Policy) (s level : String)
    (mode : p.mode = "workspace-write") (session : p.sessionId = some s) :
    prefixFor r ⟨"windows-acl",level⟩ p = (r.tempGrant s p.workspaceRoot).map (fun grant =>
      r.windowsExe ++ winGrant p.workspaceRoot grant.1 "workspace-write" (r.workspaceSid p.workspaceRoot) grant.2) := by
  cases granted : r.tempGrant s p.workspaceRoot <;> simp [prefixFor,granted,session,mode]

/-- For the bubblewrap branch at the actual subprocess handoff, recover the
ordered bind list and its authorized directory origins. Other arguments are
the fixed base, a private temp mount, delimiter, and the original shell argv. -/
theorem bwrap_handoff (r : Resources) (probe : Probe) (past : List Invocation)
    (policy : Policy) (cmd : Command) (time : Timing) (sp : Spawn) (level : String) (effective : Policy)
    (mode : policy.mode = "workspace-write")
    (sent : (prepared (host r "linux" probe) policy cmd (after (host r "linux" probe) none past) time).spawn = some sp)
    (backend : sp.authority = .confined ⟨"bwrap",level⟩ effective) :
    effective = {policy with workspaceRoot := r.fs.canonical policy.workspaceRoot} ∧
    ∃ roots, owned r.fs effective = some roots ∧
      (∀ root ∈ roots, root = r.fs.canonical effective.workspaceRoot ∨
        ∃ y ∈ effective.extra.getD [], r.fs.additional y = some root) ∧
      sp.argv = ["bwrap"] ++ bwrapBase ++ (bwrapTemp ++ roots.flatMap bindRoot) ++ ["--"] ++ inner "linux" cmd := by
  obtain ⟨root,b,profile,_,canonical,compiled,eq⟩ := stock_confined_handoff _ past policy cmd time sp (by simp [mode]) sent
  simp [host] at canonical
  subst root
  rw [eq] at backend
  cases backend
  let p := {policy with workspaceRoot := r.fs.canonical policy.workspaceRoot}
  change prefixFor r ⟨"bwrap",level⟩ p = some profile at compiled
  have pm : p.mode = "workspace-write" := mode
  cases ok : owned r.fs p with
  | none => simp [prefixFor,pm,ok] at compiled
  | some roots =>
    simp [prefixFor,pm,ok] at compiled
    refine ⟨rfl,roots,rfl,fun x hx => (owned_origin _ _ _ _ ok hx).2,?_⟩
    simp [eq,← compiled,host,List.append_assoc]

end HarnessSecurity.ShellProfiles
