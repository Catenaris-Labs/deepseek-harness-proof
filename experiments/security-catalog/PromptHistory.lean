import ReceiptBinding
import «PromptHistoryProgram.types»

namespace HarnessSecurity.PromptHistory
open Pure

structure Message where
  id : String
  kind : String
  rpcId : Option String
  deriving DecidableEq

structure Event where
  seq : Nat
  tag : String
  single : Message
  inserted : List Message

structure Entry where
  id : String
  candidate : Option String
  deriving DecidableEq

def project (inherited : Nat) (e : Event) (m : Message) : Entry :=
  ⟨m.id, if e.seq < inherited then none else
    if phSource m.kind m.rpcId.isSome then m.rpcId else none⟩

def entries (inherited : Nat) (e : Event) : List Entry :=
  if phSkip e.tag then [] else
    (if phBatch e.tag then e.inserted else [e.single]).map (project inherited e)

theorem projected_candidate (n : Nat) (e : Event) (m : Message) (rid : String) :
    (project n e m).candidate = some rid ↔ n ≤ e.seq ∧
      (m.kind = "user" ∨ m.kind = "retry") ∧ m.rpcId = some rid := by
  cases h : m.rpcId <;> by_cases past : e.seq < n <;> (simp [project,h,past,phSource]; try grind)

theorem event_membership (n : Nat) (e : Event) (a : Entry) :
    a ∈ entries n e ↔ ∃ m, project n e m = a ∧
      ((e.tag = "agent/inbox/spliced" ∧ m ∈ e.inserted) ∨
       (e.tag = "user/message" ∧ m = e.single)) := by
  by_cases batch : e.tag = "agent/inbox/spliced" <;> by_cases single : e.tag = "user/message" <;>
    simp_all [entries,phSkip,phBatch,List.mem_map] <;> grind

structure Cache where
  seen : String → Bool := fun _ => false
  known : String → Bool := fun _ => false

def step (c : Cache) (a : Entry) : Cache :=
  {seen := fun id => id == a.id || c.seen id,
   known := fun rid => c.known rid || (!c.seen a.id && a.candidate == some rid)}

def scan (c : Cache) (xs : List Entry) := xs.foldl step c

/-- The request label at the first occurrence of this message ID in log order. -/
def firstRequest (id : String) : List Entry → Option String
  | [] => none
  | a :: xs => if a.id = id then a.candidate else firstRequest id xs

theorem first_occurrence (xs : List Entry) (id rid : String) :
    firstRequest id xs = some rid ↔ ∃ pre a post, xs = pre ++ a :: post ∧
      (∀ x ∈ pre, x.id ≠ id) ∧ a.id = id ∧ a.candidate = some rid := by
  induction xs with
  | nil => simp [firstRequest]
  | cons h t ih =>
    constructor
    · intro hit
      by_cases here : h.id = id
      · exact ⟨[],h,t,rfl,by simp,here,by simpa [firstRequest,here] using hit⟩
      · obtain ⟨pre,a,post,eq,before,found,val⟩ := ih.mp (by simpa [firstRequest,here] using hit)
        exact ⟨h::pre,a,post,by simp [eq],by simpa [here] using before,found,val⟩
    · rintro ⟨pre,a,post,eq,before,found,val⟩
      cases pre with
      | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; simp [firstRequest,found,val]
      | cons p ps =>
        obtain ⟨eqHead,eqTail⟩ := List.cons.inj eq
        subst p
        have neq := before h (by simp)
        exact (by simpa [firstRequest,neq] using ih.mpr ⟨ps,a,post,eqTail,fun x hx => before x (by simp [hx]),found,val⟩)

theorem scan_iff (c : Cache) (xs : List Entry) (rid : String) :
    (scan c xs).known rid = true ↔ c.known rid = true ∨
      ∃ id, c.seen id = false ∧ firstRequest id xs = some rid := by
  induction xs generalizing c with
  | nil => simp [scan,firstRequest]
  | cons a xs ih =>
    change (scan (step c a) xs).known rid = true ↔ _
    rw [ih]
    constructor
    · rintro (hit | ⟨id,fresh,h⟩)
      · simp [step] at hit
        rcases hit with old | ⟨unseen,value⟩
        · exact Or.inl old
        · exact Or.inr ⟨a.id,unseen,by simp [firstRequest,value]⟩
      · simp [step] at fresh
        exact Or.inr ⟨id,fresh.2,by simpa [firstRequest,Ne.symm fresh.1] using h⟩
    · rintro (old | ⟨id,unseen,h⟩)
      · exact Or.inl (by simp [step,old])
      · by_cases here : a.id = id
        · have value : a.candidate = some rid := by simpa [firstRequest,here] using h
          exact Or.inl (by simp [step,here,unseen,value])
        · exact Or.inr ⟨id,by simp [step,Ne.symm here,unseen],by simpa [firstRequest,here] using h⟩

structure Cursor where
  offset : Nat := 0
  cache : Cache := {}

/-- session.seq is the length, and snapshotEvents(offset) returns its suffix. -/
def refresh (n : Nat) (log : List Event) (s : Cursor) : Cursor :=
  if s.offset = log.length then s else
    ⟨log.length,scan s.cache ((log.drop s.offset).flatMap (entries n))⟩

def indexed (n : Nat) (log : List Event) : Cursor :=
  ⟨log.length,scan {} (log.flatMap (entries n))⟩

theorem incremental_exact (n : Nat) (prior later : List Event) :
    refresh n (prior ++ later) (indexed n prior) = indexed n (prior ++ later) := by
  cases later with
  | nil => simp [refresh,indexed]
  | cons h t => simp [refresh,indexed,scan,List.foldl_append,List.flatMap_append]

theorem cold_exact (n : Nat) (log : List Event) : refresh n log {} = indexed n log := by
  simpa [indexed,scan] using incremental_exact n [] log

theorem indexed_iff (n : Nat) (log : List Event) (rid : String) :
    (indexed n log).cache.known rid = true ↔ ∃ pre a post,
      log.flatMap (entries n) = pre ++ a :: post ∧
      (∀ x ∈ pre, x.id ≠ a.id) ∧ a.candidate = some rid := by
  change (scan {} _).known rid = true ↔ _
  rw [scan_iff]
  simp only [Bool.false_eq_true, false_or, true_and]
  constructor
  · rintro ⟨id,h⟩
    obtain ⟨pre,a,post,eq,fresh,rfl,val⟩ := (first_occurrence ..).mp h
    exact ⟨pre,a,post,eq,fresh,val⟩
  · rintro ⟨pre,a,post,eq,fresh,val⟩
    exact ⟨a.id,(first_occurrence ..).mpr ⟨pre,a,post,eq,fresh,rfl,val⟩⟩

theorem log_evidence (n : Nat) (log : List Event) (rid : String)
    (hit : (indexed n log).cache.known rid = true) :
    ∃ e ∈ log, ∃ m, ((e.tag = "agent/inbox/spliced" ∧ m ∈ e.inserted) ∨
        (e.tag = "user/message" ∧ m = e.single)) ∧ n ≤ e.seq ∧
        (m.kind = "user" ∨ m.kind = "retry") ∧ m.rpcId = some rid := by
  obtain ⟨pre,a,post,eq,_,val⟩ := (indexed_iff ..).mp hit
  have mem : a ∈ log.flatMap (entries n) := by rw [eq]; simp
  obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp mem
  obtain ⟨m,rfl,hm⟩ := (event_membership ..).mp ha
  exact ⟨e,he,m,hm,(projected_candidate ..).mp val⟩

theorem retry_ack (n : Nat) (prior later : List Event) (before now : ReceiptBinding.State)
    (parts : List ReceiptBinding.Part) (rid : String) (env : ReceiptBinding.Inputs α)
    (read : env.duplicateAtEntry = (refresh n (prior ++ later) (indexed n prior)).cache.known rid)
    (hit : env.duplicateAtEntry = true) :
    ReceiptBinding.admit before now parts rid env = ⟨true,none,now⟩ ∧
    ∃ e ∈ prior ++ later, ∃ m, ((e.tag = "agent/inbox/spliced" ∧ m ∈ e.inserted) ∨
        (e.tag = "user/message" ∧ m = e.single)) ∧ n ≤ e.seq ∧
        (m.kind = "user" ∨ m.kind = "retry") ∧ m.rpcId = some rid := by
  rw [incremental_exact] at read
  exact ⟨ReceiptBinding.duplicate_at_entry _ _ _ _ _ hit,log_evidence _ _ _ (read ▸ hit)⟩

theorem indexed_monotone (n : Nat) (prior later : List Event) (rid : String)
    (hit : (indexed n prior).cache.known rid = true) :
    (indexed n (prior ++ later)).cache.known rid = true := by
  simp only [indexed,List.flatMap_append,scan,List.foldl_append] at hit ⊢
  exact (scan_iff _ _ _).mpr (Or.inl hit)

def readChunks (n : Nat) (prior : List Event) (s : Cursor) : List (List Event) → Cursor
  | [] => s
  | chunk :: rest => readChunks n (prior ++ chunk) (refresh n (prior ++ chunk) s) rest

theorem chunked_exact (n : Nat) (prior : List Event) (chunks : List (List Event)) :
    readChunks n prior (indexed n prior) chunks = indexed n (prior ++ chunks.flatten) := by
  induction chunks generalizing prior with
  | nil => simp [readChunks]
  | cons chunk rest ih => simp [readChunks,incremental_exact,ih,List.append_assoc]

def queried (c : ReceiptBinding.Inputs α) (n : Nat) (rid : String)
    (entry more1 more2 more3 : List Event) : ReceiptBinding.Inputs α :=
  {c with duplicateAtEntry := (indexed n entry).cache.known rid,
          duplicateInAdmission := (indexed n (entry ++ more1)).cache.known rid,
          duplicateAfterContent := (indexed n ((entry ++ more1) ++ more2)).cache.known rid,
          duplicateInCatch := (indexed n (((entry ++ more1) ++ more2) ++ more3)).cache.known rid}

private theorem needs_duplicate (before now : ReceiptBinding.State)
    (parts : List ReceiptBinding.Part) (rid : String) (env : ReceiptBinding.Inputs α)
    (ack : (ReceiptBinding.admit before now parts rid env).accepted = true)
    (noSend : (ReceiptBinding.admit before now parts rid env).attempted = none) :
    env.duplicateAtEntry = true ∨ env.duplicateInAdmission = true ∨
    env.duplicateAfterContent = true ∨ env.duplicateInCatch = true := by
  by_contra neg
  simp at neg
  obtain ⟨h1,h2,h3,h4⟩ := neg
  simp [ReceiptBinding.admit,h1,h2,h3,h4] at ack noSend
  repeat' split at ack <;> simp_all

/-- Correlate all four source reads with append-only snapshots of the same Session.
    Covers duplicate acknowledgments from content admission and the catch path too. -/
theorem accepted_without_send (before now : ReceiptBinding.State) (parts : List ReceiptBinding.Part)
    (n : Nat) (rid : String) (env : ReceiptBinding.Inputs α) (entry more1 more2 more3 : List Event)
    (ack : (ReceiptBinding.admit before now parts rid (queried env n rid entry more1 more2 more3)).accepted = true)
    (noSend : (ReceiptBinding.admit before now parts rid (queried env n rid entry more1 more2 more3)).attempted = none) :
    ∃ pre a post, (((entry ++ more1) ++ more2) ++ more3).flatMap (entries n) = pre ++ a :: post ∧
      (∀ x ∈ pre, x.id ≠ a.id) ∧ a.candidate = some rid := by
  apply (indexed_iff ..).mp
  rcases needs_duplicate _ _ _ _ _ ack noSend with h | h | h | h
  · exact indexed_monotone _ _ _ _ (indexed_monotone _ _ _ _ (indexed_monotone _ _ _ _ h))
  · exact indexed_monotone _ _ _ _ (indexed_monotone _ _ _ _ h)
  · exact indexed_monotone _ _ _ _ h
  · exact h

end HarnessSecurity.PromptHistory
