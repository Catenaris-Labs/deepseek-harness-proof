import PolicyPersistence

namespace HarnessSecurity.PolicyPublication
open Pure PolicyPersistence PolicyCache

/-- A single session slot, observed after the queued put settles. The file
    is what a fresh open can read on the running OS. -/
structure Slot (α : Type) where
  memory : Option α
  file : Option α

inductive Outcome
  | beforeRename | afterRename | acknowledged
  deriving DecidableEq

/-- writeAtomic renames before syncing the directory. KvTableImpl.put changes
    memory only after the backend has returned normally. -/
def publish (old : Slot α) (value : α) : Outcome → Slot α
  | .beforeRename => old
  | .afterRename => ⟨old.memory, some value⟩
  | .acknowledged => ⟨some value, some value⟩

theorem retained_or_supplied (old : Slot α) (value : α) (outcome : Outcome) :
    let next := publish old value outcome
    (next.memory = old.memory ∨ next.memory = some value) ∧
    (next.file = old.file ∨ next.file = some value) := by
  cases outcome <;> simp [publish]

/-- If every proposed row describes a prefix of the same session log, so
    does each observable copy, even after later writes fail. -/
theorem history_preserves (valid : Option α → Prop) (initial : Slot α)
    (writes : List (α × Outcome)) (mem : valid initial.memory) (disk : valid initial.file)
    (rows : ∀ w ∈ writes, valid (some w.1)) :
    let final := writes.foldl (fun s w => publish s w.1 w.2) initial
    valid final.memory ∧ valid final.file := by
  induction writes generalizing initial with
  | nil => exact ⟨mem, disk⟩
  | cons w rest ih =>
    have row := rows w (by simp)
    have kept := retained_or_supplied initial w.1 w.2
    apply ih (publish initial w.1 w.2)
    · rcases kept.1 with h | h <;> rw [h]
      · exact mem
      · exact row
    · rcases kept.2 with h | h <;> rw [h]
      · exact disk
      · exact row
    · intro item member
      exact rows item (List.mem_cons_of_mem _ member)

/-- Starting from an empty cache, both a warm table read and a fresh
    file-backed read give the full-replay permission mode after hydration. -/
theorem both_replay_mode (v : Int) (sid : String) (h : Header) (xs : List E)
    (writes : List (Record (Option String) × Outcome))
    (provenance : ∀ w ∈ writes, Backed mode none v sid h (some w.1) xs) :
    let final := writes.foldl (fun s w => publish s w.1 w.2) ⟨none, none⟩
    ∀ record ∈ [final.memory, final.file],
      prepared mode none v record sid h (numbered 0 xs) =
        .ok (cursor xs.length) (xs.foldl mode none) := by
  have empty : Backed mode none v sid h none xs := Or.inl rfl
  have good := history_preserves (fun r => Backed mode none v sid h r xs)
    ⟨none, none⟩ writes empty empty provenance
  dsimp only
  intro record member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have backed : Backed mode none v sid h record xs := by
    rcases member with h | h
    · rw [h]
      exact good.1
    · rw [h]
      exact good.2
  have restored := backed_restore mode none v sid h record xs backed
  unfold prepared
  cases hit : lookup record sid h <;> simp_all

/-- Candidate emitted by the mode projection at a cut of the shared log. -/
def prefixRecord (v : Int) (sid : String) (h : Header) (xs : List E) (cut : Nat) :
    Record (Option String) :=
  let pre := xs.take cut
  ⟨sid, identity h, ⟨v, cursor pre.length, some (pre.foldl mode none)⟩⟩

/-- Cuts can repeat or arrive out of order. A later directory-sync failure
    may leave the two observers at different cuts. -/
theorem prefix_writes_replay (v : Int) (sid : String) (h : Header) (xs : List E)
    (schedule : List (Nat × Outcome)) :
    let writes := schedule.map (fun w => (prefixRecord v sid h xs w.1, w.2))
    let final := writes.foldl (fun s w => publish s w.1 w.2) ⟨none, none⟩
    ∀ record ∈ [final.memory, final.file],
      prepared mode none v record sid h (numbered 0 xs) =
        .ok (cursor xs.length) (xs.foldl mode none) := by
  apply both_replay_mode
  intro item member
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp member
  refine Or.inr ⟨xs.take w.1, xs.drop w.1, (List.take_append_drop ..).symm, ?_⟩
  simp [prefixRecord, lookup, own_identity]

end HarnessSecurity.PolicyPublication
