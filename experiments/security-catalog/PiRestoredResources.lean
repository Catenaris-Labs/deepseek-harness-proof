import PiStockSession
import PiRestoreTools

namespace HarnessSecurity.PiRestoredResources
open Lean PiInvocation PiStockSession PiRestoreTools

inductive Route
  | model (scheduler : PermissionEntry.PiRoute)
  | nested

def policy (cfg : Config) (s : Session) (extra : List Tool) (newActive : String → Bool) : Policy :=
  ⟨cfg, base s ++ extra, (PiStockFactories.base.map Prod.fst).contains, newActive⟩

/-- Actual request list for a default startup (no command-line tool modifiers).
    Initial names may include activatable extensions. The normal request
    preserves ordering from the previous loadout when applying a delta. -/
def lists (p : Policy) (initial : List String) (rows : List Json) : List String × List String :=
  let messages := rows.filterMap systemDelta
  if messages.isEmpty then ([], initial) else
    ((loadout p.cfg (registry p.cfg p.definitions) [] initial).map Tool.name, requested p messages [])

def active (p : Policy) (initial : List String) (rows : List Json) :=
  loadout p.cfg (registry p.cfg p.definitions) (lists p initial rows).1 (lists p initial rows).2

theorem active_from_source (p : Policy) (initial : List String) (rows : List Json) :
    active p initial rows =
      (startup p (loadout p.cfg (registry p.cfg p.definitions) [] initial) none false rows).active := by
  cases empty : (rows.filterMap systemDelta).isEmpty <;>
    simp [active, lists, default_start_replays, restore, fromSystem, empty]

def origin (p : Policy) (initial : List String) (rows : List Json) : Route → PiStockRead.Origin
  | .model scheduler => .model scheduler (lists p initial rows).1 (lists p initial rows).2
  | .nested => .nested ((active p initial rows).map Tool.name)

/-- The same file decoder, index and selected ancestor walk as diskLoadout.
    A failed open or an incomplete walk yields no loaded branch. -/
def opened (parts : List (List Char)) (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) :=
  PiDiskRecovery.openRead present nonempty fresh uuid
    (PiDiskRecovery.finish PiDiskRecovery.jsonLine (PiDiskRecovery.chunks PiDiskRecovery.jsonLine parts))

def branch (disk : PiDiskRecovery.Opened) (fuel : Nat) :=
  PiBranchFile.walk (disk.rows.foldl PiBranchFile.indexEntry (fun _ => none)) fuel
    ((PiDiskRecovery.activeRows disk.rows).getLast?.elim "" (fun r => Fork.txt r "id"))

def resume (cfg : Config) (s : Session) (extra : List Tool) (newActive : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Json)
    (uuid : Nat → String) (fuel : Nat) (route : Route) (c : Call) (g : Gates) (codec : Codec)
    (ready : Bool) (h : Host) : Option Outcome := do
  let disk ← opened parts present nonempty fresh uuid
  let back ← branch disk fuel
  return observe cfg s extra (origin (policy cfg s extra newActive) initial back.reverse route) c g codec ready h

private theorem listed (cfg : Config) (s : Session) (extra : List Tool) (newActive : String → Bool)
    (initial : List String) (rows : List Json) (route : Route) (k : Kind)
    (direct : cfg.exposure k.name = "direct")
    (admitted : PiEditAuthority.permittedName cfg (base s ++ extra) k.name
      (origin (policy cfg s extra newActive) initial rows route)) :
    k.name ∈ (lists (policy cfg s extra newActive) initial rows).2 := by
  cases route with
  | model scheduler => exact admitted.1
  | nested =>
    have callable := (pi_callable_cases ..).mp admitted
    have member : k.name ∈ (active (policy cfg s extra newActive) initial rows).map Tool.name := by
      simpa [direct] using callable
    obtain ⟨t, mem, name⟩ := List.mem_map.mp member
    obtain ⟨key, requestedName, _, hit⟩ := (model_tool_iff ..).mp mem
    have same := ((registered_iff ..).mp hit).2.1
    simpa only [← same, name] using requestedName

/-- Names in a transcript never confer the identity of an executable object.
    For each of the four original factories the recorded-name alternative is
    exhaustive after a system delta, even when extensions auto-activate. -/
theorem resource_from_file (cfg : Config) (s : Session) (extra : List Tool) (newActive : String → Bool)
    (initial : List String) (parts : List (List Char)) (present nonempty : Bool) (fresh : Json)
    (uuid : Nat → String) (fuel : Nat) (route : Route) (c : Call) (g : Gates) (codec : Codec)
    (ready : Bool) (h : Host) (k : Kind) (e : PiInvocation.Entry) (trace : List Resource)
    (direct : cfg.exposure k.name = "direct")
    (seen : resume cfg s extra newActive initial parts present nonempty fresh uuid fuel route c g codec ready h =
      some (.stock k e trace)) :
    ∃ disk back, opened parts present nonempty fresh uuid = some disk ∧ branch disk fuel = some back ∧
      ((back.reverse.filterMap systemDelta = [] ∧ k.name ∈ initial) ∨
       (back.reverse.filterMap systemDelta ≠ [] ∧ k.name ∈ recorded (back.reverse.filterMap systemDelta))) ∧
      c.name = k.name ∧ e.tool = original s k ∧ e.id = c.id ∧
      (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      trace = resources s h k e.args := by
  obtain ⟨disk, diskOk, rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨back, branchOk, result⟩ := Option.bind_eq_some_iff.mp rest
  have hit := Option.some.inj result
  obtain ⟨name, impl, id, permitted, args, _, gate, _, effects⟩ := stock_authority _ _ _ _ _ _ _ _ _ _ _ _ hit
  have names := listed cfg s extra newActive initial back.reverse route k direct (name ▸ permitted)
  refine ⟨disk, back, diskOk, branchOk, ?_, name, impl, id, args, gate, effects⟩
  by_cases empty : back.reverse.filterMap systemDelta = []
  · exact Or.inl ⟨empty, by simpa [lists, empty] using names⟩
  · have builtin : (PiStockFactories.base.map Prod.fst).contains k.name = true := by cases k <;> decide
    have notEmpty : (back.reverse.filterMap systemDelta).isEmpty = false := by simpa using empty
    have source : k.name ∈ recorded (back.reverse.filterMap systemDelta) ∨
        k.name ∈ additions (policy cfg s extra newActive) (back.reverse.filterMap systemDelta) := by
      simpa only [lists, notEmpty, Bool.false_eq_true, ite_false, requested, List.foldl_nil, List.mem_append] using names
    refine Or.inr ⟨empty, source.resolve_right ?_⟩
    intro added
    have selected := (List.mem_filter.mp added).2
    change Pure.prtNew ((mentioned (back.reverse.filterMap systemDelta)).contains k.name)
      ((PiStockFactories.base.map Prod.fst).contains k.name) (newActive k.name) = true at selected
    rw [builtin] at selected
    simp [Pure.prtNew] at selected

end HarnessSecurity.PiRestoredResources
