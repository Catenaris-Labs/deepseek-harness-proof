import PiDiskRecovery
import PiCheckpointRow
import PiSessionAudit
import PiCompactionTrigger

namespace HarnessSecurity.PiSessionWrite
open Lean Fork PiBranchFile PiDiskRecovery

inductive Write | skip | create | append deriving DecidableEq, BEq, Repr

structure Session where
  rows : List Json
  index : Index
  leaf : Option String
  flushed : Bool

def conversation (e : Json) := Pure.sessionConversation (kind e) (txt (val e "message") "role")

/-- _persist sees the tentative new row already in fileEntries. -/
def plan (enabled hasFile : Bool) (s : Session) (e : Json) : Write :=
  if Pure.sessionSkipFile enabled hasFile then .skip
  else if !s.flushed then
    if (s.rows ++ [e]).any conversation then .create else .skip
  else .append

def memory (s : Session) (e : Json) (w : Write) : Session :=
  let id := txt e "id"
  ⟨s.rows ++ [e],fun key => if key = id then some e else s.index key,
   some id,s.flushed || decide (w = .create)⟩

/-- After a thrown persistence call the catch removes the tentative row,
    deletes its map key and restores the saved leaf. -/
def reverted (s : Session) (e : Json) : Session :=
  let candidate := memory s e .skip
  ⟨candidate.rows.dropLast,(fun k => if k = txt e "id" then none else candidate.index k),
    s.leaf,candidate.flushed⟩

def settle (s : Session) (e : Json) (w : Write) (ioOK : Bool) : Session × Bool :=
  if w = .skip || ioOK then (memory s e w,true) else (reverted s e,false)

/-- Effects of completed synchronous filesystem calls, in JSONL row order.
    Exclusive create requires a new file; appendFileSync creates a missing file. -/
def written (old : Option (List Json)) (s : Session) (e : Json) : Write → Option (List Json)
  | .skip => old
  | .create => some (s.rows ++ [e])
  | .append => some (old.getD [] ++ [e])

theorem failure_restores (s : Session) (e : Json) (w : Write)
    (called : w ≠ .skip) (fresh : s.index (txt e "id") = none) :
    settle s e w false = (s,false) := by
  have unchanged : reverted s e = s := by
    cases s with
    | mk rows index leaf flushed =>
      simp [reverted,memory]
      change index (txt e "id") = none at fresh
      funext k
      by_cases h : k = txt e "id"
      · subst k; simp [fresh]
      · simp [h]
  simp [settle,called,unchanged]

theorem successful_index (s : Session) (e : Json) (w : Write) :
    let next := (settle s e w true).1
    next.rows = s.rows ++ [e] ∧ next.index (txt e "id") = some e ∧
    next.leaf = some (txt e "id") ∧ ∀ k, k ≠ txt e "id" → next.index k = s.index k := by
  simp only [settle,Bool.or_true,↓reduceIte]
  refine ⟨rfl,by simp [memory],rfl,?_⟩
  intro k different
  simp [memory,different]

/-- Public appendCompaction samples the current leaf and projected system message
    before attempting persistence. The builder follows its TypeScript entry literal. -/
def checkpoint (s : Session) (messages : List Json) (id stamp summary : String) (kept : Option String)
    (tokens : Nat) (details usage fromHook : Option Json) (millis : Json) : Json :=
  PiCheckpointRow.make id s.leaf stamp summary kept tokens details usage fromHook
    (PiCompactionTrigger.currentSystem (messages.filter (fun m => txt m "role" == "system"))) millis

/-- buildSessionProjection uses the current leaf and in-memory index. A null
    leaf selects an empty branch even when previous file entries exist. -/
def fromLeaf (decodeMillis : String → Json) (fuel : Nat) (s : Session)
    (id stamp summary : String) (kept : Option String) (tokens : Nat)
    (details usage fromHook : Option Json) : Option Json := do
  let leaf := s.leaf.elim PiContextProjection.Leaf.empty PiContextProjection.Leaf.named
  let projection ← PiContextProjection.restore decodeMillis s.index (activeRows s.rows).getLast? fuel leaf
  return checkpoint s (projection.entries.flatMap Prod.snd) id stamp summary kept tokens
    details usage fromHook (decodeMillis stamp)

structure Store where
  session : Session
  disk : Option (List Json)

def advance (s : Store) (e : Json) : Store :=
  let w := plan true true s.session e
  ⟨memory s.session e w,written s.disk s.session e w⟩

def consistent (s : Store) := s.session.flushed = true → s.disk = some s.session.rows

theorem advance_consistent (s : Store) (e : Json) (h : consistent s) : consistent (advance s e) := by
  cases flushed : s.session.flushed
  · cases has : (s.session.rows ++ [e]).any conversation <;>
      simp [consistent,advance,plan,Pure.sessionSkipFile,flushed,has,written,memory]
  · have old := h flushed
    simp [consistent,advance,plan,Pure.sessionSkipFile,flushed,written,memory,old]

theorem first_conversation (s : Store) (e : Json) (pending : s.session.flushed = false)
    (chat : conversation e = true) :
    (advance s e).disk = some (s.session.rows ++ [e]) ∧ (advance s e).session.flushed = true := by
  simp [advance,plan,Pure.sessionSkipFile,pending,List.any_append,chat,written,memory]

theorem completed_writes (s : Store) (xs : List Json) (h : consistent s) :
    consistent (xs.foldl advance s) ∧ (xs.foldl advance s).session.rows = s.session.rows ++ xs := by
  induction xs generalizing s with
  | nil => simpa using h
  | cons x xs ih =>
    obtain ⟨ok,rows⟩ := ih (advance s x) (advance_consistent s x h)
    exact ⟨ok,by simpa [advance,memory,List.append_assoc] using rows⟩

/-- The checkpoint samples the leaf and projected system state after the
    preceding writes. Its complete entry is the last row written. -/
theorem last_checkpoint_on_disk (s : Store) (xs : List Json) (h : consistent s)
    (flushed : (xs.foldl advance s).session.flushed = true)
    (decodeMillis : String → Json) (rank : String → Nat)
    (earlier : ∀ k e p, (xs.foldl advance s).session.index k = some e → txt e "parentId" ≠ "" →
      (xs.foldl advance s).session.index (txt e "parentId") = some p → rank (txt e "parentId") < rank k)
    (leaf : String) (selected : (xs.foldl advance s).session.leaf = some leaf)
    (nonempty : leaf ≠ "") (parent : Json) (found : (xs.foldl advance s).session.index leaf = some parent)
    (id stamp summary : String) (kept : Option String) (tokens : Nat)
    (details usage fromHook : Option Json) :
    let before := xs.foldl advance s
    ∃ row, fromLeaf decodeMillis (rank leaf) before.session id stamp summary kept tokens details usage fromHook = some row ∧
      (advance before row).disk = some (s.session.rows ++ xs ++ [row]) ∧
      (advance before row).session.index (txt row "id") = some row := by
  obtain ⟨projection,path⟩ := PiContextProjection.named_restore_finishes decodeMillis _ rank earlier leaf nonempty
    parent found (activeRows (xs.foldl advance s).session.rows).getLast?
  obtain ⟨ok,rows⟩ := completed_writes s xs h
  refine ⟨checkpoint (xs.foldl advance s).session (projection.entries.flatMap Prod.snd) id stamp summary
    kept tokens details usage fromHook (decodeMillis stamp),?_,?_⟩
  · simp [fromLeaf,selected,path]
  · simp [advance,plan,Pure.sessionSkipFile,flushed,written,memory,ok flushed,rows]

/-- Starting on an existing named leaf, changes to unrelated branches and
    their file order cannot change any checkpoint field, including the
    system message and the parent ID. -/
theorem checkpoint_branch_local (decodeMillis : String → Json) (a b : Session) (scope : String → Prop)
    (agree : ∀ k, scope k → a.index k = b.index k)
    (parents : ∀ k e, scope k → a.index k = some e → scope (txt e "parentId") ∨ txt e "parentId" = "")
    (leaf : String) (currentA : a.leaf = some leaf) (currentB : b.leaf = some leaf)
    (nonempty : leaf ≠ "") (inside : scope leaf) (e : Json) (found : a.index leaf = some e)
    (fuel : Nat) (id stamp summary : String) (kept : Option String) (tokens : Nat)
    (details usage fromHook : Option Json) :
    fromLeaf decodeMillis fuel a id stamp summary kept tokens details usage fromHook =
      fromLeaf decodeMillis fuel b id stamp summary kept tokens details usage fromHook := by
  have path := PiContextProjection.named_leaf_private decodeMillis a.index b.index scope agree parents leaf
    nonempty inside e found (activeRows a.rows).getLast? (activeRows b.rows).getLast? fuel
  simp only [fromLeaf,currentA,currentB,Option.elim_some,path,checkpoint]

/-- Connect completed writes to the existing real JSONL reader and session
    projection. The host delivers exactly the surviving disk lines, decoded
    across arbitrary chunk boundaries. -/
theorem completed_reopen (s : Store) (xs : List Json) (h : consistent s)
    (flushed : (xs.foldl advance s).session.flushed = true)
    (head : Json) (rest : List Json) (layout : s.session.rows ++ xs = head :: rest)
    (encode : Json → List Char) (parse : Decoder) (parts : List (List Char))
    (survive : parts.flatten = (((xs.foldl advance s).disk.getD []).map
      (fun e => encode e ++ ['\n'])).flatten)
    (line : ∀ e ∈ head :: rest, '\n' ∉ encode e)
    (codec : ∀ e ∈ head :: rest, parse (String.ofList (encode e)) = some e)
    (blank : parse "" = none) (header : headerOK head = true) (v : Int)
    (current : Pure.pdCurrent v = true) (version : (val head "version").getInt?.toOption = some v)
    (fresh : Json) (uuid : Nat → String) (millis : String → Json) (fuel : Nat) :
    recover parse parts true true fresh uuid millis fuel = reopened millis (head :: rest) fuel := by
  obtain ⟨ok,rows⟩ := completed_writes s xs h
  rw [ok flushed,rows,layout] at survive
  apply recover_from_surviving_lines parse parts ((head :: rest).map encode) [] head rest v fresh uuid millis fuel
  · simpa [Function.comp_def] using survive
  · simpa using line
  · have decode : ∀ (es : List Json), (∀ e ∈ es, parse (String.ofList (encode e)) = some e) →
          (es.map encode).filterMap (fun l => parse (String.ofList l)) = es := by
      intro es; induction es with
      | nil => simp
      | cons x xs ih =>
        intro ok
        simp only [List.map_cons,List.filterMap_cons,ok x List.mem_cons_self]
        exact congrArg (x :: ·) (ih (fun e he => ok e (List.mem_cons_of_mem _ he)))
    exact decode _ codec
  · exact header
  · exact current
  · exact version
  · simp
  · exact blank

end HarnessSecurity.PiSessionWrite
