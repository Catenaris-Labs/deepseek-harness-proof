import PiExtensions
import PiObjectKeys
import SpillStorage
import «PiTrustStoreProgram.types»

namespace HarnessSecurity.PiTrustStore
open Pure

/-- Keys are the spellings stored in trust.json. An update path is the result
    of normalizeCwd for that update. The comparison key is supplied by Pi's
    platform path API. The initial file may contain multiple equivalent keys. -/
structure Entry where
  path : String
  decision : Option Bool
  deriving DecidableEq, Repr

def plan (selected cwd parent : String) (hasParent includeSession : Bool) : List Entry :=
  (ptUpdates selected parent hasParent includeSession).toList.filterMap fun op =>
    match op with
    | "cwd.true" => some ⟨cwd,some true⟩
    | "cwd.false" => some ⟨cwd,some false⟩
    | "cwd.null" => some ⟨cwd,none⟩
    | "parent.true" => some ⟨parent,some true⟩
    | _ => none

def applyUpdate (key : String → String) (rows : List Entry) (u : Entry) :=
  (rows.filter fun e => key e.path != key u.path) ++
    (if ptKeep u.decision.isNone then [u] else [])

/-- writeTrustFile sorts UTF-16 keys into a plain object. JSON.stringify
    enumerates array-index property names first even after that insertion sort.
    The initial rows are the own entries yielded by readTrustFile. -/
def sorted (rows : List Entry) := rows.mergeSort fun x y =>
  match PiObjectKeys.index x.path, PiObjectKeys.index y.path with
  | some i,some j => i ≤ j
  | some _,none => true
  | none,some _ => false
  | none,none => decide (SpillStorage.jsUnits x.path ≤ SpillStorage.jsUnits y.path)

/-- One successful locked read/modify/write. Reads between distinct calls
    may observe intervening commits. Session-only prompt choices skip setMany. -/
def setMany (key : String → String) (rows updates : List Entry) :=
  sorted (updates.foldl (applyUpdate key) rows)

def history (key : String → String) (rows : List Entry) (batches : List (List Entry)) :=
  batches.foldl (setMany key) rows

def latest (key : String → String) (k : String) (updates : List Entry) :=
  updates.reverse.find? (fun u => key u.path == k)

private theorem apply_member (key : String → String) (s : List Entry) (u e : Entry) :
    e ∈ applyUpdate key s u ↔
      if key u.path = key e.path then e = u ∧ u.decision.isSome = true else e ∈ s := by
  cases u with
  | mk p d =>
    cases d <;> by_cases eq : key p = key e.path <;>
      simp [applyUpdate,ptKeep,eq] <;> grind

private theorem latest_append (key : String → String) (k : String) (xs ys : List Entry) :
    latest key k (xs ++ ys) = (latest key k ys).orElse (fun _ => latest key k xs) := by
  simp only [latest,List.reverse_append,List.find?_append]
  cases ys.reverse.find? (fun u => key u.path == k) <;> rfl

private theorem fold_member (key : String → String) (s us : List Entry) (e : Entry) :
    e ∈ us.foldl (applyUpdate key) s ↔
      match latest key (key e.path) us with
      | none => e ∈ s
      | some u => e = u ∧ u.decision.isSome = true := by
  induction us generalizing s with
  | nil => simp [latest]
  | cons u us ih =>
    rw [List.foldl_cons,ih,apply_member]
    rw [show u::us = [u] ++ us from rfl,latest_append]
    cases latest key (key e.path) us with
    | some v => rfl
    | none => by_cases eq : key u.path = key e.path <;> simp [latest,eq]

/-- Last write wins per path-equivalence class, including deletions. The
    result is about the exact spelling and value independently of file order. -/
theorem history_member (key : String → String) (s : List Entry) (bs : List (List Entry)) (e : Entry) :
    e ∈ history key s bs ↔
      match latest key (key e.path) bs.flatten with
      | none => e ∈ s
      | some u => e = u ∧ u.decision.isSome = true := by
  induction bs generalizing s with
  | nil => simp [history,latest]
  | cons b bs ih =>
    change e ∈ history key (setMany key s b) bs ↔ _
    rw [ih]
    have saved : e ∈ setMany key s b ↔ e ∈ b.foldl (applyUpdate key) s :=
      (List.mergeSort_perm ..).mem_iff
    rw [List.flatten_cons,latest_append]
    cases latest key (key e.path) bs.flatten with
    | some v => rfl
    | none => simpa only [Option.orElse] using saved.trans (fold_member key s b e)

def localEntry (key : String → String) (rows : List Entry) (dir : String) :=
  rows.find? fun e => key e.path == key dir && e.decision.isSome

/-- dirs starts at canonical cwd and walks through dirname to the root. -/
def lookup (key : String → String) (rows : List Entry) (dirs : List String) :=
  dirs.findSome? (localEntry key rows)

theorem nearest_exact (key : String → String) (rows : List Entry) (dirs : List String) (e : Entry) :
    lookup key rows dirs = some e ↔
      ∃ before dir after, dirs = before ++ dir :: after ∧
        (∀ d ∈ before, localEntry key rows d = none) ∧ localEntry key rows dir = some e := by
  induction dirs with
  | nil => simp [lookup]
  | cons d ds ih =>
    cases h : localEntry key rows d with
    | none =>
      have skip : lookup key rows (d::ds) = lookup key rows ds := by simp [lookup,h]
      rw [skip]
      constructor
      · intro hit
        obtain ⟨pre,dir,post,eq,absent,last⟩ := ih.mp hit
        exact ⟨d::pre,dir,post,by simp [eq],by simpa only [List.mem_cons,forall_eq_or_imp] using And.intro h absent,last⟩
      · rintro ⟨pre,dir,post,eq,absent,last⟩
        cases pre with
        | nil => simp only [List.nil_append,List.cons.injEq] at eq
                 exact False.elim (by rw [← eq.1,h] at last; contradiction)
        | cons a more =>
          simp only [List.cons_append,List.cons.injEq] at eq
          exact ih.mpr ⟨more,dir,post,eq.2,fun k hk => absent k (by simp [hk]),last⟩
    | some v =>
      constructor
      · intro hit
        have eq : v = e := by simpa [lookup,h] using hit
        exact ⟨[],d,ds,rfl,by simp,eq ▸ h⟩
      · rintro ⟨pre,dir,post,eq,absent,last⟩
        cases pre with
        | nil => simp_all [lookup]
        | cons a more => simp only [List.cons_append,List.cons.injEq] at eq
                         have := absent a (by simp); simp_all

/-- A saved grant seen by a later fresh startup has a nearest ancestor and an
    origin: either the latest matching write granted it, or it was present in
    the initial file and no matching path was updated. -/
theorem saved_grant_origin (key : String → String) (initial : List Entry) (bs : List (List Entry))
    (dirs : List String) (e : Entry) (hit : lookup key (history key initial bs) dirs = some e)
    (yes : e.decision = some true) :
    (∃ before dir after, dirs = before ++ dir :: after ∧ key e.path = key dir ∧
      ∀ d ∈ before, localEntry key (history key initial bs) d = none) ∧
    (latest key (key e.path) bs.flatten = some e ∨
      (latest key (key e.path) bs.flatten = none ∧ e ∈ initial)) := by
  obtain ⟨before,dir,after,shape,absent,found⟩ := (nearest_exact ..).mp hit
  have matchKey : key e.path = key dir := by simpa [yes] using List.find?_some found
  refine ⟨⟨before,dir,after,shape,matchKey,absent⟩,?_⟩
  have source := (history_member key initial bs e).mp (List.mem_of_find?_eq_some found)
  cases last : latest key (key e.path) bs.flatten with
  | none => exact Or.inr ⟨rfl,by simpa [last] using source⟩
  | some u => simp [last] at source; simp [source.1]

theorem local_after_write (key : String → String) (initial : List Entry) (bs : List (List Entry))
    (dir : String) (u : Entry) (last : latest key (key dir) bs.flatten = some u) :
    localEntry key (history key initial bs) dir = if u.decision.isSome then some u else none := by
  have uk : key u.path = key dir := by simpa only [beq_iff_eq] using List.find?_some last
  cases found : localEntry key (history key initial bs) dir with
  | none =>
    cases d : u.decision with
    | none => simp
    | some v =>
      have mem := (history_member key initial bs u).mpr (by simp [uk,last,d])
      have absent := List.find?_eq_none.mp found u mem
      simp [uk,d] at absent
  | some e =>
    have facts : key e.path = key dir ∧ e.decision.isSome = true := by simpa using List.find?_some found
    have bound := (history_member key initial bs e).mp (List.mem_of_find?_eq_some found)
    rw [facts.1,last] at bound
    simp_all

private theorem parent_plan (cwd parent : String) (session : Bool) :
    plan ("Trust parent folder (" ++ parent ++ ")") cwd parent true session =
      [⟨parent,some true⟩,⟨cwd,none⟩] := by
  have distinct : "Trust parent folder (" ++ parent ++ ")" ≠ "Trust" := by
    intro h
    have size := congrArg String.length h
    simp [String.length_append] at size
    change 21 + parent.length + 1 = 5 at size
    omega
  simp [plan,ptUpdates,distinct]

/-- The parent option explicitly removes every local alias. The next startup
    then selects the named parent even if the child previously had a denial. -/
theorem parent_choice_inherits (key : String → String) (initial : List Entry) (before : List (List Entry))
    (cwd parent : String) (session : Bool) (ancestors : List String) (distinct : key cwd ≠ key parent) :
    let change := plan ("Trust parent folder (" ++ parent ++ ")") cwd parent true session
    let file := history key initial (before ++ [change])
    lookup key file (cwd::parent::ancestors) = some ⟨parent,some true⟩ := by
  intro change file
  have child := local_after_write key initial (before ++ [change]) cwd ⟨cwd,none⟩
    (by simp [change,parent_plan,List.flatten_append,latest])
  have grant := local_after_write key initial (before ++ [change]) parent ⟨parent,some true⟩
    (by simp [change,parent_plan,List.flatten_append,latest,distinct])
  change localEntry key file cwd = none at child
  change localEntry key file parent = some _ at grant
  simp [lookup,child,grant]

theorem fresh_prompt_exact (label parent : String) (hasParent ui : Bool) :
    let answer := ptChoice label parent hasParent true
    true ∈ PiTrust.phases none none true true ui (answer != "unknown") (answer == "true") ↔
      ui = true ∧ (label = "Trust" ∨ (hasParent = true ∧ label = "Trust parent folder (" ++ parent ++ ")") ∨
        label = "Trust (this session only)") := by
  dsimp only
  rw [PiTrust.protected_project_discovery_requires_authority]
  simp only [ptChoice]
  repeat' split
  all_goals simp_all

inductive Source
  | prompt (label cwd parent : String) (hasParent includeSession : Bool)
  | reload (cwd : String) (same trusted protectedNow readOK hadDecision writeOK : Bool)
  deriving Repr

def writes : Source → List Entry
  | .prompt label cwd parent hp sessions => plan label cwd parent hp sessions
  | .reload cwd same trusted protectedNow readOK saved writeOK =>
    if piReloadOutcome same trusted protectedNow readOK saved writeOK = "saved" then [⟨cwd,some true⟩] else []

def authorizes : Source → String → Prop
  | .prompt label cwd parent hp _, path =>
    (label = "Trust" ∧ path = cwd) ∨ (hp = true ∧ label = "Trust parent folder (" ++ parent ++ ")" ∧ path = parent)
  | .reload cwd same trusted protectedNow readOK saved writeOK, path =>
    path = cwd ∧ same = true ∧ trusted = true ∧ protectedNow = true ∧ readOK = true ∧ saved = false ∧ writeOK = true

private theorem grant_from_action (a : Source) (e : Entry) (yes : e.decision = some true)
    (member : e ∈ writes a) : authorizes a e.path := by
  cases a with
  | prompt label cwd parent hp sessions =>
    simp only [writes,plan,ptUpdates] at member
    split at member
    · simp_all [authorizes]
    · split at member
      · simp at member; grind [authorizes]
      · repeat' split at member
        all_goals simp_all [authorizes]
  | reload cwd same trusted protectedNow readOK saved writeOK =>
    simp only [writes] at member
    split at member
    · rename_i outcome
      have h := (PiTrust.implicit_reload_grant_exact ..).mp outcome
      simp at member; simp_all [authorizes]
    · simp at member

def batches (as : List Source) := (as.map writes).filter (fun b => !b.isEmpty)

def SavedAuthority (key : String → String) (initial : List Entry) (as : List Source) (dirs : List String) : Prop :=
  let file := history key initial (batches as)
  let read := lookup key file dirs
  ∃ e, read = some e ∧ e.decision = some true ∧
        (∃ before dir after, dirs = before ++ dir :: after ∧ key e.path = key dir ∧
          ∀ d ∈ before, localEntry key file d = none) ∧
        ((latest key (key e.path) (batches as).flatten = none ∧ e ∈ initial) ∨
         (latest key (key e.path) (batches as).flatten = some e ∧ ∃ a ∈ as, e ∈ writes a ∧ authorizes a e.path))

theorem protected_start_authority (key : String → String) (initial : List Entry) (as : List Source)
    (dirs : List String) (ui selected positive : Bool) :
    let file := history key initial (batches as)
    let read := lookup key file dirs
    true ∈ PiTrust.phases none (read.bind Entry.decision) true true ui selected positive →
      ((read.bind Entry.decision) = none ∧ ui = true ∧ selected = true ∧ positive = true) ∨
      SavedAuthority key initial as dirs := by
  intro file read discovered
  cases (PiTrust.protected_project_discovery_requires_authority ..).mp discovered with
  | inr explicit => exact Or.inl explicit
  | inl stored =>
    obtain ⟨e,found,yes⟩ := Option.bind_eq_some_iff.mp stored
    obtain ⟨nearest,origin⟩ := saved_grant_origin key initial (batches as) dirs e found yes
    refine Or.inr ⟨e,found,yes,nearest,?_⟩
    cases origin with
    | inr old => exact Or.inl old
    | inl last =>
      have mem : e ∈ (batches as).flatten := List.mem_reverse.mp (List.mem_of_find?_eq_some last)
      obtain ⟨batch,bm,member⟩ := List.mem_flatten.mp mem
      obtain ⟨a,am,eq⟩ := List.mem_map.mp (List.mem_filter.mp bm).1
      subst batch
      exact Or.inr ⟨last,a,am,member,grant_from_action a e yes member⟩

/-- Follow the authority all the way to a protected stock startup's dynamic
    import. A user/builtin source is stated explicitly because paths from
    project and public candidates may compare equal after resolution. -/
theorem import_authority (key : String → String) (initial : List Entry) (as : List Source) (dirs : List String)
    (p : PiExtensions.Paths) (cfg : PiExtensions.ProjectConfig) (user builtins : List PiExtensions.Entry)
    (label parent : String) (hasParent ui phase pre : Bool) (disabled ok failed cached : List String)
    (valid : String → Bool) (imp : String) :
    let stored := (lookup key (history key initial (batches as)) dirs).bind Entry.decision
    let choice := ptChoice label parent hasParent true
    phase ∈ PiTrust.phases none stored true true ui (choice != "unknown") (choice == "true") →
    imp ∈ (PiExtensions.runImports p.canonical valid cached (PiExtensions.fileAttempts p pre disabled ok failed
      (PiExtensions.inputs phase cfg user builtins))).1 →
    (∃ e ∈ user ++ builtins, e.enabled = true ∧ p.canonical (p.load (p.merge e.path)) = imp) ∨
    SavedAuthority key initial as dirs ∨
    (stored = none ∧ ui = true ∧ (label = "Trust" ∨
      (hasParent = true ∧ label = "Trust parent folder (" ++ parent ++ ")") ∨ label = "Trust (this session only)")) := by
  intro stored choice atPhase called
  cases PiExtensions.launch_import_authority _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ atPhase called with
  | inl publicSource => exact Or.inl publicSource
  | inr decision =>
    have opened := (PiTrust.protected_project_discovery_requires_authority ..).mpr decision
    cases protected_start_authority key initial as dirs ui (choice != "unknown") (choice == "true") opened with
    | inr saved => exact Or.inr (Or.inl saved)
    | inl fresh =>
      change stored = none ∧ _ at fresh
      rw [fresh.1] at opened
      exact Or.inr (Or.inr ⟨fresh.1,(fresh_prompt_exact label parent hasParent ui).mp opened⟩)

end HarnessSecurity.PiTrustStore
