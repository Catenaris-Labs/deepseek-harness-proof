import PiRestoredResources

namespace HarnessSecurity.PiListAuthority
open PiInvocation PiStockSession

inductive Request | access (dir : String) | stat (path : String) | readdir (dir : String)
  deriving DecidableEq, BEq, Repr

structure IO where
  existsAt : String → Bool
  directory : String → Bool
  /-- Sorted host listing after lower-case locale comparison. A failed listing
      or failing sort has no subsequent entry stats. -/
  entries : String → Option (List String)
  join : String → String → String
  /-- Remaining suffix length identifies the probe occurrence in the sorted listing. -/
  statReturned : Nat → String → Bool

/-- The effective number of successful results is fixed by JS floor/max.
    A stat that throws still issues a request and consumes no output slot. -/
def children (io : IO) (dir : String) : List String → Nat → List Request
  | [], _ | _ :: _, 0 => []
  | name :: rest, n+1 =>
    let path := io.join dir name
    .stat path :: children io dir rest (if io.statReturned rest.length path then n else n+1)

theorem child_resource (io : IO) (dir : String) (names : List String) (budget : Nat) (req : Request)
    (hit : req ∈ children io dir names budget) : ∃ n ∈ names, req = .stat (io.join dir n) := by
  induction names generalizing budget with
  | nil => simp [children] at hit
  | cons name rest ih =>
    cases budget with
    | zero => simp [children] at hit
    | succ n =>
      rcases List.mem_cons.mp hit with rfl | later
      · exact ⟨name,by simp,rfl⟩
      · obtain ⟨child, mem, eq⟩ := ih _ later
        exact ⟨child,List.mem_cons_of_mem _ mem,eq⟩

def afterResolve (io : IO) (dir : String) (budget : Nat) : List Request :=
  .access dir :: (if io.existsAt dir then .stat dir :: (if io.directory dir then
    .readdir dir :: ((io.entries dir).toList.flatMap fun names => children io dir names budget) else []) else [])

theorem resource (io : IO) (dir : String) (budget : Nat) (req : Request)
    (seen : req ∈ afterResolve io dir budget) :
    req = .access dir ∨ (io.existsAt dir = true ∧ (req = .stat dir ∨
      (io.directory dir = true ∧ (req = .readdir dir ∨
        ∃ names, io.entries dir = some names ∧ ∃ name ∈ names, req = .stat (io.join dir name))))) := by
  cases existsHere : io.existsAt dir <;> cases isDir : io.directory dir <;> simp_all [afterResolve]
  rcases seen with eq | eq | eq | ⟨names, result, child⟩
  · exact Or.inl eq
  · exact Or.inr (Or.inl eq)
  · exact Or.inr (Or.inr (Or.inl eq))
  · exact Or.inr (Or.inr (Or.inr ⟨names,result,child_resource _ _ _ _ _ child⟩))

structure Args where
  path : String
  limit : Nat

def spelling (args : Args) := if args.path.isEmpty then "." else args.path

def run (s : Session) (paths : PiStockWrite.Paths) (io : IO) (args : Args) (live aborted : Bool) :=
  if !live || aborted then [] else
    ((PiStockWrite.target paths s.cwd s.cwd ⟨spelling args, ""⟩).toList.flatMap fun dir =>
      afterResolve io dir args.limit)

def originalLs (s : Session) : Tool :=
  ⟨"ls",s.definition "createLsToolDefinition",s.schema "createLsToolDefinition"⟩

def dispatched (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (fields : Nat → Args) (io : IO) (aborted : Bool) : List Request :=
  match (observe cfg s extra origin c g codec ready h).entry with
  | some e => if e.tool.name = "ls" ∧ !extra.any (fun t => t.name == "ls") then
      run s h.paths io (fields e.args) h.contextLive aborted else []
  | none => []

theorem invocation_resource (cfg : Config) (s : Session) (extra : List Tool) (origin : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host)
    (fields : Nat → Args) (io : IO) (aborted : Bool) (req : Request)
    (seen : req ∈ dispatched cfg s extra origin c g codec ready h fields io aborted) :
    ∃ e dir, (observe cfg s extra origin c g codec ready h).entry = some e ∧
      c.name = "ls" ∧ e.tool = originalLs s ∧ e.id = c.id ∧
      PiEditAuthority.permittedName cfg (base s ++ extra) c.name origin ∧
      (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      h.contextLive = true ∧ aborted = false ∧
      PiStockWrite.target h.paths s.cwd s.cwd ⟨spelling (fields e.args), ""⟩ = some dir ∧
      req ∈ afterResolve io dir (fields e.args).limit := by
  cases chosen : (observe cfg s extra origin c g codec ready h).entry with
  | none => simp [dispatched,chosen] at seen
  | some e =>
    obtain ⟨reg, perm, id, checked, veto⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ chosen
    have toolName := ((registered_iff ..).mp reg).2.1
    by_cases original : e.tool.name = "ls" ∧ (!extra.any (fun t => t.name == "ls")) = true
    · have named : c.name = "ls" := toolName.symm.trans original.1
      have noShadow : extra.reverse.find? (fun t => t.name == "ls") = none := by
        apply List.find?_eq_none.mpr
        intro t mem
        have absent := original.2
        have member := List.mem_reverse.mp mem
        simp at absent
        simpa using absent t member
      have lookup : (base s).reverse.find? (fun t => t.name == "ls") = some (originalLs s) := rfl
      rw [named, registry_by_name, List.reverse_append, List.find?_append, noShadow, lookup] at reg
      have factory : e.tool = originalLs s := by split at reg <;> simp_all
      cases live : h.contextLive <;> cases stop : aborted <;> simp [dispatched,chosen,original,run,live,stop] at seen
      obtain ⟨dir,resolved,trace⟩ := seen
      exact ⟨e,dir,rfl,named,factory,id,perm,checked,veto,rfl,rfl,resolved,trace⟩
    · simp only [dispatched, chosen] at seen
      split at seen
      · contradiction
      · cases seen

def fromFile (cfg : Config) (s : Session) (extra : List Tool) (newActive : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Lean.Json)
    (uuid : Nat → String) (fuel : Nat) (route : PiRestoredResources.Route) (c : Call) (g : Gates)
    (codec : Codec) (ready : Bool) (h : Host) (fields : Nat → Args) (io : IO) (aborted : Bool) := do
  let disk ← PiRestoredResources.opened parts present nonempty fresh uuid
  let back ← PiRestoredResources.branch disk fuel
  let origin := PiRestoredResources.origin (PiRestoredResources.policy cfg s extra newActive) initial back.reverse route
  return dispatched cfg s extra origin c g codec ready h fields io aborted

theorem file_resource (cfg : Config) (s : Session) (extra : List Tool) (newActive : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Lean.Json)
    (uuid : Nat → String) (fuel : Nat) (route : PiRestoredResources.Route) (c : Call) (g : Gates)
    (codec : Codec) (ready : Bool) (h : Host) (fields : Nat → Args) (io : IO) (aborted : Bool)
    (trace : List Request) (req : Request) (issued : req ∈ trace)
    (completed : fromFile cfg s extra newActive initial parts present nonempty fresh uuid fuel route c g codec ready h fields io aborted = some trace) :
    ∃ disk back e dir, PiRestoredResources.opened parts present nonempty fresh uuid = some disk ∧
      PiRestoredResources.branch disk fuel = some back ∧
      (observe cfg s extra (PiRestoredResources.origin (PiRestoredResources.policy cfg s extra newActive)
        initial back.reverse route) c g codec ready h).entry = some e ∧
      c.name = "ls" ∧ e.tool = originalLs s ∧ e.id = c.id ∧
      PiEditAuthority.permittedName cfg (base s ++ extra) c.name
        (PiRestoredResources.origin (PiRestoredResources.policy cfg s extra newActive) initial back.reverse route) ∧
      (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
      PiStockWrite.target h.paths s.cwd s.cwd ⟨spelling (fields e.args), ""⟩ = some dir ∧
      req ∈ afterResolve io dir (fields e.args).limit := by
  obtain ⟨disk,opened,rest⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨back,branch,result⟩ := Option.bind_eq_some_iff.mp rest
  have traceEq := Option.some.inj result
  rw [← traceEq] at issued
  obtain ⟨e,dir,atBody,name,impl,id,perm,args,_,_,_,dest,pathRead⟩ :=
    invocation_resource _ _ _ _ _ _ _ _ _ _ _ _ _ issued
  exact ⟨disk,back,e,dir,opened,branch,atBody,name,impl,id,perm,args,dest,pathRead⟩

end HarnessSecurity.PiListAuthority
