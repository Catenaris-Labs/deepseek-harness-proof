import PiRestoreTools
import «PiPendingToolProgram.types»

namespace HarnessSecurity.PiPendingTools
open PiInvocation PiRestoreTools Lean

/-- Ordered definitions and configuration sampled when the registry is built.
    defaultEnabled k represents the effective definition's defaultActive !== false. -/
structure Catalog where
  cfg : Config
  base : List Tool
  extensions : List Tool
  defaultEnabled : String → Bool

def Catalog.all (c : Catalog) := c.base ++ c.extensions
def Catalog.keys (c : Catalog) := (values c.cfg c.all).map Tool.name
def Catalog.auto (c : Catalog) (k : String) :=
  Pure.pptAutomatic (Pure.pptDeclarable (c.cfg.exposure k)) (c.defaultEnabled k)

def Catalog.policy (c : Catalog) : Policy :=
  ⟨c.cfg,c.all,(c.base.map Tool.name).contains,c.auto⟩

structure Options where
  names : Option (List String) := none
  includeExtensions : Bool := false

structure Live where
  catalog : Catalog
  state : State

def names (s : State) := s.active.map Tool.name

/-- Refresh adds independently eligible names before consulting the pending set. -/
def independent (old next : Catalog) (s : State) (o : Options) :=
  let retained := (o.names.getD (names s)).filter (allowed next.cfg)
  let extra := if next.cfg.limited then
      next.keys.filter fun k => next.cfg.acceptedName k && Pure.pptDeclarable (next.cfg.exposure k)
    else if o.includeExtensions then
      ((next.extensions.filter fun t => allowed next.cfg t.name).map Tool.name).filter next.auto
    else if o.names.isNone then
      let prior := old.keys.filter old.auto
      next.keys.filter fun k => Pure.pptNew (prior.contains k) (next.auto k)
    else []
  retained ++ extra

def selected (c : Catalog) (s : State) (requested : List String) :=
  loadout c.cfg (registry c.cfg c.all) (names s) requested

def install (s : State) (tools : List Tool) : State :=
  {s with active := tools, pending := s.pending.filter fun k => !(tools.map Tool.name).contains k}

def lost (s : State) (tools : List Tool) :=
  (names s).any fun k => Pure.pptLost ((tools.map Tool.name).contains k) (s.restored.contains k)

def refreshNames (x : Live) (next : Catalog) (o : Options) :=
  (independent x.catalog next x.state o ++ x.state.pending).eraseDups

inductive Action
  | prepare (requested : List String)
  | set (requested : List String)
  | refresh (catalog : Catalog) (options : Options)
  /-- _startRun reaches the clear immediately before agent.prompt. -/
  | start

def step (x : Live) : Action → Live
  | .prepare req => {x with state := {x.state with active := selected x.catalog x.state req}}
  | .set req =>
    let tools := selected x.catalog x.state req
    let installed := install x.state tools
    ⟨x.catalog, if lost x.state tools then {installed with pending := []} else installed⟩
  | .refresh next o => ⟨next, install x.state (selected next x.state (refreshNames x next o))⟩
  | .start => {x with state := {x.state with pending := []}}

def run (x : Live) (actions : List Action) := actions.foldl step x

/-- The exact source events that invalidate one pending name: a session run
    begins, selection consumes that name, or a set call drops a restored tool. -/
def survives (x : Live) (key : String) : Action → Bool
  | .start => false
  | .prepare _ => true
  | .set req =>
    let tools := selected x.catalog x.state req
    !lost x.state tools && !(tools.map Tool.name).contains key
  | .refresh next o => !((selected next x.state (refreshNames x next o)).map Tool.name).contains key

def uninterrupted (key : String) (x : Live) : List Action → Bool
  | [] => true
  | a :: rest => survives x key a && uninterrupted key (step x a) rest

theorem pending_step (x : Live) (key : String) (a : Action) :
    key ∈ (step x a).state.pending ↔ key ∈ x.state.pending ∧ survives x key a = true := by
  cases a with
  | prepare req => simp [step,survives]
  | start => simp [step,survives]
  | refresh next o => simp [step,install,survives]
  | set req =>
    cases h : lost x.state (selected x.catalog x.state req) <;> simp [step,install,survives,h]

theorem pending_history (x : Live) (key : String) (actions : List Action) :
    key ∈ (run x actions).state.pending ↔ key ∈ x.state.pending ∧ uninterrupted key x actions = true := by
  induction actions generalizing x with
  | nil => simp [run,uninterrupted]
  | cons a rest ih =>
    change key ∈ (run (step x a) rest).state.pending ↔ _
    rw [ih,pending_step]
    simp [uninterrupted,and_assoc]

theorem run_start_expires (x : Live) (before after : List Action) (key : String) :
    key ∉ (run x (before ++ .start :: after)).state.pending := by
  change key ∉ (List.foldl step x (before ++ .start :: after)).state.pending
  rw [List.foldl_append,List.foldl_cons]
  intro h
  exact List.not_mem_nil ((pending_history _ key after).mp h).1

theorem explicit_revocation (x : Live) (req : List String) (key : String)
    (previous : key ∈ names x.state) (restored : key ∈ x.state.restored)
    (removed : key ∉ (selected x.catalog x.state req).map Tool.name) :
    (step x (.set req)).state.pending = [] := by
  have cleared : lost x.state (selected x.catalog x.state req) = true := by
    exact List.any_eq_true.mpr ⟨key,previous,by simp [Pure.pptLost,removed,restored]⟩
  simp [step,cleared]

theorem refresh_entry (x : Live) (next : Catalog) (o : Options)
    (route : PermissionEntry.PiRoute) (c : Call) (g : Gates) (code : Codec) (ctx : Bool) (e : PiInvocation.Entry)
    (hit : enter route (step x (.refresh next o)).state.active c g code ctx = some e) :
    registry next.cfg next.all c.name = some e.tool ∧
      canActivate next.cfg (registry next.cfg next.all) c.name = true ∧
      (c.name ∈ independent x.catalog next x.state o ∨ c.name ∈ x.state.pending) := by
  obtain ⟨req,activated,definition⟩ := model_enter_authority _ _ _ _ _ _ _ _ _ _ hit
  exact ⟨definition,activated,by simpa [refreshNames] using req⟩

/-- If no current registration or explicit option independently requests
    the name, an eventual entry traces to this file's original pending name
    and a continuous lifetime. The executed definition is the current one. -/
theorem delayed_entry_from_restore (initial next : Catalog) (old : List Tool) (mods : List String)
    (rows : List Json) (actions : List Action) (o : Options)
    (route : PermissionEntry.PiRoute) (c : Call) (g : Gates) (code : Codec) (ctx : Bool) (e : PiInvocation.Entry) :
    let start : Live := ⟨initial,restore initial.policy old mods rows⟩
    let x := run start actions
    c.name ∉ independent x.catalog next x.state o →
    enter route (step x (.refresh next o)).state.active c g code ctx = some e →
      registry next.cfg next.all c.name = some e.tool ∧
      canActivate next.cfg (registry next.cfg next.all) c.name = true ∧
      allowed initial.cfg c.name = true ∧ c.name ∈ requested initial.policy (rows.filterMap systemDelta) mods ∧
      c.name ∉ (restore initial.policy old mods rows).active.map Tool.name ∧
      uninterrupted c.name start actions = true := by
  intro start x noOther hit
  obtain ⟨current,active,mechanism⟩ := refresh_entry _ _ _ _ _ _ _ _ _ hit
  obtain ⟨pending,alive⟩ := (pending_history start c.name actions).mp (mechanism.resolve_left noOther)
  obtain ⟨allowedAtRestore,source,notActive⟩ := pending_requires_admission _ _ _ _ _ pending
  exact ⟨current,active,allowedAtRestore,source,notActive,alive⟩

/-- Resolve the source of a delayed entry all the way back to the selected
    file records, even when other tool definitions changed in the interval. -/
theorem file_delayed_entry (initial next : Catalog) (old : List Tool) (mods : List String)
    (parts : List (List Char)) (present nonempty : Bool) (fresh : Json) (uuid : Nat → String)
    (fuel : Nat) (state : State)
    (loaded : diskLoadout initial.policy old mods parts present nonempty fresh uuid fuel = some state)
    (actions : List Action) (o : Options) (route : PermissionEntry.PiRoute) (c : Call)
    (g : Gates) (code : Codec) (ctx : Bool) (e : PiInvocation.Entry) :
    let start : Live := ⟨initial,state⟩
    let x := run start actions
    c.name ∉ independent x.catalog next x.state o →
    enter route (step x (.refresh next o)).state.active c g code ctx = some e →
    ∃ disk back, PiDiskRecovery.openRead present nonempty fresh uuid
          (PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine parts)) = some disk ∧
      PiBranchFile.walk (disk.rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel
        ((PiDiskRecovery.activeRows disk.rows).getLast?.elim "" (fun r => Fork.txt r "id")) = some back ∧
      registry next.cfg next.all c.name = some e.tool ∧
      canActivate next.cfg (registry next.cfg next.all) c.name = true ∧
      allowed initial.cfg c.name = true ∧ c.name ∈ requested initial.policy (back.reverse.filterMap systemDelta) mods ∧
      c.name ∉ names state ∧ uninterrupted c.name start actions = true := by
  obtain ⟨disk,back,opened,walked,rfl⟩ := disk_restore_branch _ _ _ _ _ _ _ _ _ _ loaded
  intro start x absent hit
  exact ⟨disk,back,opened,walked,delayed_entry_from_restore _ _ _ _ _ _ _ _ _ _ _ _ _ absent hit⟩

end HarnessSecurity.PiPendingTools
