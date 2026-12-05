import PiTrustCache

namespace HarnessSecurity.PiPromptFiles
open Pure

/-- Observations at discovery, the subsequent existence check, and the actual
    read can differ. None from the read represents an exception. -/
structure FileView where
  path : String
  discovered : Bool
  stillExists : Bool
  read : Option String
  deriving Repr

structure PairView where
  system : FileView
  appendFile : FileView

def stripBom (text : String) : String :=
  if text.startsWith (String.singleton (Char.ofNat 65279)) then (text.drop 1).toString else text

def resolve (f : FileView) : String :=
  if f.stillExists then (f.read.map stripBom).getD f.path else f.path

def discover (trusted : Bool) (project globalFile : FileView) : Option String :=
  let origin := piPromptOrigin trusted project.discovered globalFile.discovered
  if origin = "project" then some (resolve project)
  else if origin = "global" then some (resolve globalFile)
  else none

structure Sections where
  preamble : String
  addendum : Option String
  deriving DecidableEq, Repr

/-- The two final structured fields in the stock session. The built-in
    preamble is taken from the pinned section builder. -/
def sections (trusted : Bool) (project globalFiles : PairView) (builtin : String) : Sections :=
  let custom := (discover trusted project.system globalFiles.system).getD ""
  let appended := (discover trusted project.appendFile globalFiles.appendFile).getD ""
  ⟨if custom.isEmpty then builtin else custom,
   if appended.isEmpty then none else some ("<addendum>\n" ++ appended ++ "\n</addendum>")⟩

theorem denied_discovery (p g : FileView) :
    discover false p g = (if g.discovered then some (resolve g) else none) := by
  cases p with | mk pp pd pe pr =>
    cases g with | mk gp gd ge gr => cases pd <;> cases gd <;> rfl

/-- The project can vary in presence, path, contents and read errors. -/
theorem denied_project_noninterference (a b globalFiles : PairView) (builtin : String) :
    sections false a globalFiles builtin = sections false b globalFiles builtin := by
  simp only [sections, denied_discovery]

theorem trusted_project_selected (p g : FileView) (present : p.discovered = true) :
    discover true p g = some (resolve p) := by
  cases p with | mk pp pd pe pr =>
    cases g with | mk gp gd ge gr => cases pd <;> cases gd <;> simp_all [discover, piPromptOrigin]

theorem failed_read_returns_selected_path (f : FileView) (failed : f.read = none) :
    resolve f = f.path := by simp [resolve, failed]

theorem vanished_file_returns_selected_path (f : FileView) (gone : f.stillExists = false) :
    resolve f = f.path := by simp [resolve, gone]

/-- When changing only the project files changes a final field on a cached
    launch, the earlier callback for this cwd granted trust. Its input need
    not match the trust file or protected resources at the later launch. -/
theorem cached_project_influence_requires_grant (events : List PiTrustCache.Event) (cwd : String)
    (receipt : PiTrustCache.Receipt) (hit : (PiTrustCache.run {} events).cache cwd = some receipt)
    (a b globalFiles : PairView) (builtin : String)
    (changed : sections (PiTrustCache.verdict receipt.sample) a globalFiles builtin ≠
      sections (PiTrustCache.verdict receipt.sample) b globalFiles builtin) :
    receipt.cwd = cwd ∧ PiTrustCache.origin events receipt ∧
      (receipt.sample.stored = some true ∨ (receipt.sample.stored = none ∧
        (receipt.sample.protectedNow = false ∨ PiTrustCache.consent receipt.sample))) := by
  obtain ⟨same, origin⟩ := PiTrustCache.cached_origin events cwd receipt hit
  cases h : PiTrustCache.verdict receipt.sample with
  | false => exact False.elim (changed (by rw [h]; exact denied_project_noninterference ..))
  | true => exact ⟨same, origin, (PiTrustCache.allows_iff _).mp h⟩

end HarnessSecurity.PiPromptFiles
