import PiSearchGrantBinding

namespace HarnessSecurity.PiSearchDefaults
open PiSearchGrant PiSearchGrantBinding PiInvocation PiPendingTools

/-- The eight original definitions followed by the two statically declared
    bundled tools. Dynamic MCP registrations need their own case. -/
def levels : List (String × String) := PiSearchGrantSource.stockExposure ++
  PiBundledSurface.declarations.map fun row => (row.toolName,row.exposure)

theorem stock_levels : levels =
    [("read","direct"),("bash","direct"),("powershell","direct"),("edit","direct"),
     ("write","direct"),("grep","direct"),("find","direct"),("ls","direct"),
     ("codemode","model-only"),("tool_search","model-only")] := rfl

/-- Keep the actual current exposure in the premise. A same-name definition
    introduced by an extension may have a different exposure. -/
theorem no_store (runtime : Nat) (xs : List Change) (heap : Heap) (cfg : Config)
    (s : PiStockSession.Session) (r : Registration) (o : PiStockRead.Origin) (c : Call)
    (g : Gates) (codec : Codec) (ready : Bool) (x : Live) (fields : Nat → Query) (p : Path)
    (stock : ∀ k ∈ x.catalog.keys, (k,x.catalog.cfg.exposure k) ∈ levels) :
    issue runtime xs heap cfg s r o c g codec ready x fields p = none := by
  cases result : issue runtime xs heap cfg s r o c g codec ready x fields p with
  | none => rfl
  | some w =>
    obtain ⟨_,_,issued⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨e,_,rest⟩ := Option.bind_eq_some_iff.mp issued
    obtain ⟨_,_,effect⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,_,_,nonempty,_,_,_⟩ := (body_iff ..).mp effect
    have someKey : ∃ key, key ∈ hits x (fields e.args) := by
      cases eq : hits x (fields e.args) with
      | nil => exact False.elim (nonempty eq)
      | cons head tail => exact ⟨head,by simp⟩
    obtain ⟨key,member⟩ := someKey
    obtain ⟨listed,_,kind⟩ := PiToolSearchAuthority.receipt_source _ _ _ _ _ member
    have known := stock key listed
    rcases kind with left | right
    · simp [stock_levels,left] at known
    · simp [stock_levels,right] at known

/-- Build the static registry from the two existing source-generated
    inventories. IDs and schemas can vary between sessions. -/
def staticCatalog (s : PiStockSession.Session) (cfg : Config) : Catalog :=
  ⟨{cfg with exposure := fun k => (levels.lookup k).getD "direct"},
    PiStockSession.base s,PiBundledSurface.declarations.map (fun row =>
      ⟨row.toolName,s.definition row.extensionName,s.schema row.extensionName⟩),
    fun k => PiSearchGrantSource.stockExposure.any (fun row => row.1 == k)⟩

theorem static_keys (s : PiStockSession.Session) (cfg : Config) (k : String)
    (key : k ∈ (staticCatalog s cfg).keys) :
    (k,(staticCatalog s cfg).cfg.exposure k) ∈ levels := by
  let cat := staticCatalog s cfg
  obtain ⟨t,seen,name⟩ := List.mem_map.mp key
  obtain ⟨_,_,a,b,rev,_⟩ := (registered_iff ..).mp ((values_iff cat.cfg cat.all t).mp seen)
  have member : t ∈ cat.all.reverse := by simp [rev]
  have valid : k ∈ cat.all.map Tool.name := List.mem_map.mpr ⟨t,List.mem_reverse.mp member,name⟩
  have exactNames : cat.all.map Tool.name = levels.map Prod.fst := rfl
  rw [exactNames,stock_levels] at valid
  simp at valid
  change (k,(levels.lookup k).getD "direct") ∈ levels
  rcases valid with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

theorem static_session_no_store (runtime : Nat) (xs : List Change) (heap : Heap) (cfg : Config)
    (s : PiStockSession.Session) (r : Registration) (o : PiStockRead.Origin) (c : Call)
    (g : Gates) (codec : Codec) (ready : Bool) (state : PiRestoreTools.State)
    (fields : Nat → Query) (p : Path) :
    issue runtime xs heap cfg s r o c g codec ready ⟨staticCatalog s cfg,state⟩ fields p = none :=
  no_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ (static_keys s cfg)

end HarnessSecurity.PiSearchDefaults
