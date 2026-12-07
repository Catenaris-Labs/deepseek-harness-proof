import PiBundledSurface
import PiListAuthority
import PiPowerShellAuthority
import PiSearchAuthority

namespace HarnessSecurity.PiRegistryCoverage
open PiStockSession PiInvocation

/-- Each constructor uses the factory already used in its resource theorem. -/
inductive Builtin
  | initial (kind : Kind)
  | list
  | powershell
  | search (kind : PiSearchAuthority.ToolKind)
  deriving DecidableEq, Repr

def implementation (s : Session) : Builtin → Tool
  | .initial k => original s k
  | .list => PiListAuthority.originalLs s
  | .powershell => PiPowerShellAuthority.definition s
  | .search k => PiSearchAuthority.definition s k

def order : List Builtin := [.initial .read,.initial .bash,.powershell,.initial .edit,
  .initial .write,.search .grep,.search .find,.list]

/-- This equality reduces against the generated createAllToolDefinitions rows,
    including registration order, definition and schema identity. -/
theorem factory_inventory (s : Session) : base s = order.map (implementation s) := rfl

theorem distinct_names (s : Session) : ((base s).map Tool.name).Nodup := by
  change (PiStockFactories.base.map Prod.fst).Nodup
  decide

/-- Last registration wins, even when an extension reuses a builtin name.
    With no overriding registration, every observed entry selects one
    of the eight original definitions to which the resource proofs apply. -/
theorem entry_cases (cfg : Config) (s : Session) (extra : List Tool) (o : PiStockRead.Origin)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (e : PiInvocation.Entry)
    (entered : (observe cfg s extra o c g codec ready h).entry = some e) :
    (extra.reverse.find? (fun t => t.name == c.name) = some e.tool) ∨
    (extra.reverse.find? (fun t => t.name == c.name) = none ∧
     ∃ k ∈ order, PiBuiltinDispatch.Authorized cfg s extra o c g codec e (implementation s k)) := by
  obtain ⟨reg,perm,id,args,hook⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ entered
  obtain ⟨allowed,name,_⟩ := (registered_iff ..).mp reg
  simp only [registry_by_name,allowed,↓reduceIte,List.reverse_append,List.find?_append] at reg
  cases hit : extra.reverse.find? (fun t => t.name == c.name) with
  | some t =>
    simp [hit] at reg
    exact Or.inl (congrArg some reg)
  | none =>
    have found : (base s).reverse.find? (fun t => t.name == c.name) = some e.tool := by simpa [hit] using reg
    have member := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
    rw [factory_inventory] at member
    obtain ⟨k,listed,selected⟩ := List.mem_map.mp member
    exact Or.inr ⟨rfl,k,listed,⟨selected.symm,name.symm.trans (congrArg Tool.name selected.symm),
      id,perm,selected.symm ▸ args,hook⟩⟩

/-- A fresh registry without additional definitions is still covered after
    loading a branch from disk. The file can change which tool is callable. -/
theorem restored_stock (cfg : Config) (s : Session) (initial : List String)
    (newActive : String → Bool) (parts : List (List Char)) (present nonempty : Bool)
    (fresh : Lean.Json) (uuid : Nat → String) (fuel : Nat) (route : PiRestoredResources.Route)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (out : Outcome) (e : PiInvocation.Entry)
    (restored : PiRestoredResources.resume cfg s [] newActive initial parts present nonempty fresh uuid fuel
      route c g codec ready h = some out) (entered : out.entry = some e) :
    ∃ disk back k, PiRestoredResources.opened parts present nonempty fresh uuid = some disk ∧
      PiRestoredResources.branch disk fuel = some back ∧ k ∈ order ∧
      PiBuiltinDispatch.Authorized cfg s [] (PiRestoredResources.origin (PiRestoredResources.policy cfg s [] newActive)
        initial back.reverse route) c g codec e (implementation s k) := by
  obtain ⟨disk,file,rest⟩ := Option.bind_eq_some_iff.mp restored
  obtain ⟨back,walk,result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  obtain absent | ⟨_,k,listed,cert⟩ := entry_cases _ _ _ _ _ _ _ _ _ _ entered
  · cases absent
  · exact ⟨disk,back,k,file,walk,listed,cert⟩

theorem cli_extension_factories : PiBundledSurface.extensions = ["llama.cpp","codemode","tool-search","mcp"] := rfl

theorem bundled_model_tools (row : PiBundledSurface.Row) (declared : row ∈ PiBundledSurface.declarations) :
    (row.toolName = "codemode" ∨ row.toolName = "tool_search") ∧ row.active = false ∧ row.exposure = "model-only" := by
  simp [PiBundledSurface.declarations] at declared
  rcases declared with rfl | rfl <;> decide

/-- Replaying a loadout can expose these tools to the model. Even a loaded
    tool with its original exposure cannot be called via the nested runner. -/
theorem bundled_nested_unreachable (cfg : Config) (s : Session) (extra : List Tool) (active : List String)
    (c : Call) (g : Gates) (codec : Codec) (ready : Bool) (h : Host) (row : PiBundledSurface.Row)
    (declared : row ∈ PiBundledSurface.declarations) (called : c.name = row.toolName)
    (asRegistered : cfg.exposure row.toolName = row.exposure) :
    (observe cfg s extra (.nested active) c g codec ready h).entry = none := by
  cases entered : (observe cfg s extra (.nested active) c g codec ready h).entry with
  | none => rfl
  | some e =>
    obtain ⟨_,perm,_,_,_⟩ := all_entries_authorized _ _ _ _ _ _ _ _ _ _ entered
    have visibility := (bundled_model_tools row declared).2.2
    simp [PiEditAuthority.permittedName,called,asRegistered,visibility,Pure.piCallable] at perm

end HarnessSecurity.PiRegistryCoverage
