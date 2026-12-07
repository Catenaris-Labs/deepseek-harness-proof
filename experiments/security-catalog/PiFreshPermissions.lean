import PiSearchDefaults

namespace HarnessSecurity.PiFreshPermissions
open PiSearchDefaults PiPendingTools PiStockSession PiInvocation

/-- Constructor registry refresh before the first model call, with no
    restrictions, overrides, dynamic definitions or pending restored names. -/
def startup (s : Session) (includeExtensions : Bool) : Live :=
  let catalog := staticCatalog s builtinConfig
  let initial : Live := ⟨catalog,⟨[],[],[]⟩⟩
  step initial (.refresh catalog ⟨some PiToolDefaults.requested,includeExtensions⟩)

private theorem requested (s : Session) (ext : Bool) :
    let cat := staticCatalog s builtinConfig
    refreshNames ⟨cat,⟨[],[],[]⟩⟩ cat ⟨some PiToolDefaults.requested,ext⟩ = PiToolDefaults.requested := by
  cases ext <;> rfl

private theorem modelTools (s : Session) :
    let cat := staticCatalog s builtinConfig
    loadout cat.cfg (registry cat.cfg cat.all) [] PiToolDefaults.requested = kinds.map (original s) := by
  rfl

private theorem initialActive (s : Session) (ext : Bool) :
    (startup s ext).state.active = kinds.map (original s) := by
  let cat := staticCatalog s builtinConfig
  change loadout cat.cfg (registry cat.cfg cat.all) []
    (refreshNames ⟨cat,⟨[],[],[]⟩⟩ cat ⟨some PiToolDefaults.requested,ext⟩) = _
  rw [requested]
  exact modelTools s

private theorem initialNames (s : Session) (ext : Bool) :
    names (startup s ext).state = PiToolDefaults.requested := by
  unfold names
  rw [initialActive]
  rfl

theorem fresh_lists (s : Session) (ext : Bool) :
    (startup s ext).state.active = kinds.map (original s) ∧
    nested (startup s ext).catalog.cfg (names (startup s ext).state)
      (values (startup s ext).catalog.cfg (startup s ext).catalog.all) = kinds.map (original s) := by
  refine ⟨initialActive s ext,?_⟩
  rw [initialNames]
  rfl

theorem no_system_messages (s : Session) (ext : Bool) (mods : List String) :
    (PiRestoreTools.fromSystem (startup s ext).catalog.policy (startup s ext).state.active mods []).active =
      kinds.map (original s) := initialActive s ext

inductive Route
  | model (route : PermissionEntry.PiRoute)
  | nested

def origin (s : Session) (ext : Bool) : Route → PiStockRead.Origin
  | .model route => .model route [] (names (startup s ext).state)
  | .nested => .nested (names (startup s ext).state)

theorem call_list (s : Session) (ext : Bool) (route : Route) :
    (PiStockRead.sourceTools (startup s ext).catalog.cfg (startup s ext).catalog.all
      (origin s ext route)).2 = kinds.map (original s) := by
  cases route with
  | nested => exact (fresh_lists s ext).2
  | model route =>
    change loadout _ _ [] (names (startup s ext).state) = _
    rw [initialNames]
    exact modelTools s

/-- In this constructor state every successful entry, including a nested
    entry, has the original factory's resource trace. -/
theorem authorized_resources (s : Session) (ext : Bool) (route : Route) (c : Call) (g : Gates)
    (codec : Codec) (ready : Bool) (h : Host) (e : PiInvocation.Entry)
    (entered : (observe (startup s ext).catalog.cfg s (startup s ext).catalog.extensions
      (origin s ext route) c g codec ready h).entry = some e) :
    ∃ k : Kind, c.name = k.name ∧ e.tool = original s k ∧
      (∃ raw, codec.prepare e.tool c.raw = some raw ∧ codec.validate e.tool raw = some e.args) ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
      observe (startup s ext).catalog.cfg s (startup s ext).catalog.extensions
        (origin s ext route) c g codec ready h = .stock k e (resources s h k e.args) := by
  let cat := (startup s ext).catalog
  have ran := (observed_entry ..).symm.trans entered
  obtain ⟨sel,checked,_,_,hook,_⟩ := (enter_iff ..).mp ran
  change selection (PiStockRead.sourceTools cat.cfg cat.all (origin s ext route)).2 c = some e.tool at sel
  rw [call_list] at sel
  have member := List.mem_of_find?_eq_some sel
  obtain ⟨k,_,equal⟩ := List.mem_map.mp member
  have name : k.name = c.name := by
    have accepted : e.tool.name = c.name := by simpa using List.find?_some sel
    exact (congrArg Tool.name equal).trans accepted
  refine ⟨k,name.symm,equal.symm,checked,hook,(stock_iff ..).mpr ⟨ran,?_,?_,rfl⟩⟩
  · rw [← name]
    cases k <;> rfl
  · rw [← name]
    cases k <;> rfl

end HarnessSecurity.PiFreshPermissions
