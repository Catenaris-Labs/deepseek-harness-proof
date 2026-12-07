import PiMcpStartSource
import PiFreshPermissions

namespace HarnessSecurity.PiMcpStart
open PiMcpStartSource PiFreshPermissions

/-- File entries represent the presence of a config at the indicated read.
    This predicate is for the stock no-config branch only. -/
def absentAtStartup (trusted : Bool) (present : Scope → Bool) : Prop :=
  ∀ file ∈ reads trusted, present file = false

theorem files_consulted (trusted : Bool) (present : Scope → Bool) :
    absentAtStartup trusted present ↔ present .global = false ∧
      (trusted = true → present .project = false) := by
  cases trusted <;> simp [absentAtStartup, reads]

/-- Inputs are the entries after the config overlay and the registrations
    that survived name shadowing. Disabled entries do not start a connection. -/
theorem start_candidate (configured registered : List (Option Bool)) (setting : Option Bool) :
    setting ∈ launches configured registered ↔
      (setting ∈ configured ∨ setting ∈ registered) ∧ setting ≠ some false := by
  simp [launches, enabled, or_and_right]

theorem empty_or_disabled (configured registered : List (Option Bool))
    (off : ∀ x ∈ configured ++ registered, x = some false) :
    launches configured registered = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x member
  obtain ⟨whereFrom,live⟩ := (start_candidate _ _ _).mp member
  exact live (off x (List.mem_append.mpr whereFrom))

/-- A present file can modify the complete map, including overriding an earlier
    global entry. For absence, readConfigFile returns with the original map. -/
def readFiles (present : Scope → Bool) (applyFile : Scope → List (Option Bool) → List (Option Bool))
    (files : List Scope) := files.foldl fun previous file =>
  if present file then applyFile file previous else previous

theorem missing_preserves (files : List Scope) (present : Scope → Bool)
    (applyFile : Scope → List (Option Bool) → List (Option Bool))
    (missing : ∀ file ∈ files, present file = false) (initial : List (Option Bool)) :
    readFiles present applyFile files initial = initial := by
  induction files generalizing initial with
  | nil => rfl
  | cons file rest ih =>
    have miss := missing file (by simp)
    have tail : ∀ x ∈ rest, present x = false := fun x hx => missing x (by simp [hx])
    simpa [readFiles,miss] using ih tail initial

def scheduled (trusted : Bool) (present : Scope → Bool)
    (applyFile : Scope → List (Option Bool) → List (Option Bool))
    (registered : List (Option Bool)) :=
  launches (readFiles present applyFile (reads trusted) []) registered

theorem stock_no_connection (trusted : Bool) (present : Scope → Bool)
    (applyFile : Scope → List (Option Bool) → List (Option Bool))
    (noFiles : absentAtStartup trusted present) :
    scheduled trusted present applyFile [] = [] := by
  unfold scheduled
  rw [missing_preserves _ _ _ noFiles]
  rfl

/-- A startup with no configured or registered server schedules no MCP
    connection and the static constructor's two dispatch routes see exactly
    the source-listed four original tools. The static catalog is explicit. -/
theorem empty_start_lists (session : PiStockSession.Session) (extensions : Bool) (route : Route)
    (trusted : Bool) (present : Scope → Bool) (applyFile : Scope → List (Option Bool) → List (Option Bool))
    (noFiles : absentAtStartup trusted present) :
    scheduled trusted present applyFile [] = [] ∧
    (PiStockRead.sourceTools (startup session extensions).catalog.cfg (startup session extensions).catalog.all
      (origin session extensions route)).2 = PiStockSession.kinds.map (PiStockSession.original session) :=
  ⟨stock_no_connection _ _ _ noFiles,call_list ..⟩

end HarnessSecurity.PiMcpStart
