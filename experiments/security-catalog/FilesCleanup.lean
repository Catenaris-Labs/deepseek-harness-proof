import FilesTransport
import Init.Data.List.Sort.Lemmas

namespace HarnessSecurity.FilesCleanup
open Pure

structure Entry where
  id : String
  filename : String
  created : Int
  deriving DecidableEq, Repr

structure Page where
  rows : List Entry
  more : Bool
  lastId : Option String
  deriving DecidableEq, Repr

def hasPrefix (e : Entry) := e.filename.startsWith cleanupPrefix

def retain (count : Nat) (previous rows : List Entry) :=
  (((previous ++ rows.filter hasPrefix).mergeSort (fun a b => a.created ≤ b.created)).take count)

/-- A finite stream of decoded pages. Running out of supplied pages before
a stopping cursor includes a failed read and a still-pending read, neither of
which reaches the deletion loop. Entries carry filenames as provenance. -/
def collect (count : Nat) (cursor : Option String) (previous : List Entry) :
    List Page → Option (List Entry)
  | [] => none
  | p :: rest =>
    let kept := retain count previous p.rows
    if cleanupMore p.more p.lastId.isNone (p.lastId == cursor) then collect count p.lastId kept rest
    else some kept

/-- Successful DELETE replies precede the first failed request. That failed
request is observable too. Later requests have not been dispatched. -/
def attempted (count : Nat) (pages : List Page) (successes : Nat) : List String :=
  (((collect count none [] pages).getD []).take (successes + 1)).map Entry.id

/-- True exactly while all pages read so far require another page. -/
def needsPage (cursor : Option String) : List Page → Bool
  | [] => true
  | p :: rest => cleanupMore p.more p.lastId.isNone (p.lastId == cursor) && needsPage p.lastId rest

theorem waiting_iff (count : Nat) (cursor : Option String) (previous : List Entry) (pages : List Page) :
    (collect count cursor previous pages).isNone = needsPage cursor pages := by
  induction pages generalizing cursor previous with
  | nil => rfl
  | cons p tail ih =>
    cases h : cleanupMore p.more p.lastId.isNone (p.lastId == cursor) <;> simp [collect,needsPage,h,ih]

theorem unfinished_listing_no_delete (count successes : Nat) (pages : List Page)
    (waiting : needsPage none pages = true) : attempted count pages successes = [] := by
  have h := waiting_iff count none [] pages
  rw [waiting] at h
  cases c : collect count none [] pages <;> simp_all [attempted]

private theorem from_rows (count : Nat) (cursor : Option String) (previous : List Entry) (pages : List Page)
    (picked : List Entry) (done : collect count cursor previous pages = some picked) (e : Entry) (mem : e ∈ picked) :
    e ∈ previous ∨ ∃ p ∈ pages, e ∈ p.rows ∧ hasPrefix e = true := by
  induction pages generalizing cursor previous with
  | nil => simp [collect] at done
  | cons p rest ih =>
    let kept := retain count previous p.rows
    have source (h : e ∈ kept) : e ∈ previous ∨ (e ∈ p.rows ∧ hasPrefix e = true) := by
      have ht := List.mem_of_mem_take h
      simpa using ht
    unfold collect at done
    split at done
    · rcases ih _ _ done with inKept | old
      · rcases source inKept with prior | here
        · exact Or.inl prior
        · exact Or.inr ⟨p,by simp,here⟩
      · obtain ⟨q,m,found⟩ := old
        exact Or.inr ⟨q,List.mem_cons_of_mem _ m,found⟩
    · cases done
      rcases source mem with prior | here
      · exact Or.inl prior
      · exact Or.inr ⟨p,by simp,here⟩

theorem deletion_provenance (count successes : Nat) (pages : List Page) (id : String)
    (sent : id ∈ attempted count pages successes) :
    ∃ p ∈ pages, ∃ e ∈ p.rows, e.filename.startsWith "dsh-" = true ∧ e.id = id := by
  cases d : collect count none [] pages with
  | none => simp [attempted,d] at sent
  | some chosen =>
    obtain ⟨e,m,eq⟩ := List.mem_map.mp sent
    have seen : e ∈ chosen := by simpa [d] using List.mem_of_mem_take m
    rcases from_rows _ _ _ _ _ d e seen with bad | found
    · simp at bad
    · obtain ⟨p,mp,me,ok⟩ := found
      exact ⟨p,mp,e,me,ok,eq⟩

private theorem cap (count : Nat) (cursor : Option String) (prev : List Entry) (pages : List Page)
    (picked : List Entry) (h : collect count cursor prev pages = some picked) : picked.length ≤ count := by
  induction pages generalizing cursor prev with
  | nil => simp [collect] at h
  | cons p rest ih =>
    unfold collect at h
    split at h
    · exact ih _ _ h
    · cases h
      simp [retain]

theorem bounded_dispatch (count successes : Nat) (pages : List Page) :
    (attempted count pages successes).length ≤ count ∧ (attempted count pages successes).length ≤ successes + 1 := by
  cases d : collect count none [] pages with
  | none => simp [attempted,d]
  | some chosen =>
    have bound := cap _ _ _ _ _ d
    simp [attempted,d]
    omega

def visiblePage (p : Page) := {p with rows := p.rows.filter hasPrefix}

private theorem filter_step (count : Nat) (cursor : Option String) (prev : List Entry) (pages : List Page) :
    collect count cursor prev (pages.map visiblePage) = collect count cursor prev pages := by
  induction pages generalizing cursor prev with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons,collect,visiblePage]
    have keep : retain count prev (p.rows.filter hasPrefix) = retain count prev p.rows := by simp [retain]
    rw [keep]
    split <;> simp_all

theorem unrelated_rows_invisible (count successes : Nat) (left right : List Page)
    (same : left.map visiblePage = right.map visiblePage) :
    attempted count left successes = attempted count right successes := by
  have eq := congrArg (collect count none []) same
  simpa only [filter_step,attempted] using congrArg (fun r : Option (List Entry) => ((r.getD []).take (successes+1)).map Entry.id) eq

end HarnessSecurity.FilesCleanup
