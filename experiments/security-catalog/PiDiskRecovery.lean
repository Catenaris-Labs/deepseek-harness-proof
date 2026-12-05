import PiContextProjection
import «PiDiskProgram.types»

namespace HarnessSecurity.PiDiskRecovery
open Lean Fork PiBranchFile PiContextProjection

/-- Node's UTF-8 decoder supplies characters. The parser returns exactly the
    truthy parsed JSON values that the loader keeps, in the source domain. -/
abbrev Decoder := String → Option Json

def jsonLine (line : String) : Option Json := do
  let e ← (Json.parse line).toOption
  match e with
  | .null | .bool false | .str "" => none
  | .num n => if n.mantissa == 0 then none else some e
  | _ => some e

structure Scan where
  rowsRev : List Json := []
  pendingRev : List Char := []

def flush (parse : Decoder) (s : Scan) :=
  ((parse (String.ofList s.pendingRev.reverse)).toList ++ s.rowsRev)

def step (parse : Decoder) (s : Scan) (c : Char) : Scan :=
  if c = '\n' then ⟨flush parse s, []⟩ else {s with pendingRev := c :: s.pendingRev}

def feed (parse : Decoder) (s : Scan) (chars : List Char) := chars.foldl (step parse) s

def chunks (parse : Decoder) (parts : List (List Char)) :=
  parts.foldl (feed parse) {}

def headerOK (e : Json) := !Pure.pdRejectHeader (kind e) (val e "id").getStr?.isOk

structure Readback where
  rows : List Json := []
  appendLF : Bool := false
  deriving BEq

def finish (parse : Decoder) (s : Scan) : Readback :=
  let rows := (flush parse s).reverse
  if rows.head?.any headerOK then ⟨rows,!s.pendingRev.isEmpty⟩ else {}

theorem chunk_boundaries (parse : Decoder) (s : Scan) (parts : List (List Char)) :
    parts.foldl (feed parse) s = feed parse s parts.flatten := by
  induction parts generalizing s with
  | nil => rfl
  | cons p ps ih => simp [List.foldl_cons, ih, feed]

private theorem feed_unbroken (parse : Decoder) (s : Scan) (chars : List Char)
    (clean : '\n' ∉ chars) :
    feed parse s chars = {s with pendingRev := chars.reverse ++ s.pendingRev} := by
  induction chars generalizing s with
  | nil => simp [feed]
  | cons c cs ih =>
    have head : c ≠ '\n' := fun h => clean (by simp [h])
    have tail : '\n' ∉ cs := fun h => clean (List.mem_cons_of_mem _ h)
    change feed parse (step parse s c) cs = _
    simp [ih _ tail, step, head, List.append_assoc]

/-- Replay a sequence of fully delimited physical lines. Malformed lines can
    be interspersed anywhere, and each parsed occurrence is kept in order. -/
theorem physical_lines (parse : Decoder) (lines : List (List Char)) (rev : List Json)
    (clean : ∀ line ∈ lines, '\n' ∉ line) :
    (lines.map (· ++ ['\n'])).foldl (feed parse) ⟨rev,[]⟩ =
      ⟨(lines.filterMap (fun cs => parse (String.ofList cs))).reverse ++ rev,[]⟩ := by
  induction lines generalizing rev with
  | nil => simp
  | cons l ls ih =>
    have head := clean l (by simp)
    have tail : ∀ cs ∈ ls, '\n' ∉ cs := fun cs h => clean cs (List.mem_cons_of_mem _ h)
    have one : feed parse ⟨rev,[]⟩ (l ++ ['\n']) =
        ⟨(parse (String.ofList l)).toList ++ rev,[]⟩ := by
      change (l ++ ['\n']).foldl _ _ = _
      rw [List.foldl_append]
      change step parse (feed parse ⟨rev,[]⟩ l) '\n' = _
      simp [feed_unbroken _ _ _ head, step, flush]
    simp only [List.map_cons, List.foldl_cons, one, ih _ tail]
    cases h : parse (String.ofList l) <;> simp [h, List.append_assoc]

/-- A valid session only gains a separator during read repair. Re-reading
    after that append returns exactly the same entries and requests no repair. -/
theorem repair_preserves_rows (parse : Decoder) (blank : parse "" = none) (s : Scan) :
    finish parse (step parse s '\n') = {finish parse s with appendLF := false} := by
  have flushed : flush parse (step parse s '\n') = flush parse s := by
    simp [step, flush, blank]
  have clear : (step parse s '\n').pendingRev = [] := by simp [step]
  unfold finish
  rw [flushed, clear]
  dsimp only
  split <;> rfl

/-- For a newline-aligned surviving prefix with a valid header, a torn last
    record that does not parse contributes no row, even without a final LF. -/
theorem torn_tail (parse : Decoder) (rows : List Json) (header : rows.head?.any headerOK = true)
    (tail : List Char) (clean : '\n' ∉ tail) (incomplete : parse (String.ofList tail) = none) :
    finish parse (feed parse ⟨rows.reverse,[]⟩ tail) = ⟨rows,!tail.isEmpty⟩ := by
  simp [feed_unbroken _ _ _ clean, finish, flush, incomplete, header]

theorem complete_tail (parse : Decoder) (rows : List Json) (tail : List Char) (e : Json)
    (clean : '\n' ∉ tail) (parsed : parse (String.ofList tail) = some e)
    (header : (rows ++ [e]).head?.any headerOK = true) :
    finish parse (feed parse ⟨rows.reverse,[]⟩ tail) = ⟨rows ++ [e],!tail.isEmpty⟩ := by
  simp [feed_unbroken _ _ _ clean, finish, flush, parsed]
  simpa using header

private def erase (e : Json) (k : String) : Json := match e with
  | .obj kv => .obj (kv.erase k)
  | other => other

private def setOptional (e : Json) (k : String) (value : Option Json) :=
  value.elim (erase e k) (e.setObjVal! k ·)

/-- Work on the same evolving array as migrateV1ToV2. A forward target
    may still have its old id; a self-target already has its new id. -/
def migrateTree (uuid : Nat → String) (rows : List Json) : List Json := Id.run do
  let mut entries := rows.toArray
  let mut parent := Json.null
  let mut draws := 0
  for i in [:entries.size] do
    let e := entries[i]!
    if kind e = "session" then
      entries := entries.set! i (e.setObjVal! "version" (toJson 2))
    else
      let id := toJson ((uuid draws).take 8).toString
      draws := draws + 1
      let tagged := (e.setObjVal! "id" id).setObjVal! "parentId" parent
      parent := id
      entries := entries.set! i tagged
      let old := val e "firstKeptEntryIndex"
      if kind e = "compaction" && old.getNum?.isOk then
        let target := old.getNat?.toOption.bind (fun n => entries[n]?)
        let mapped := match target with
          | some t => if kind t = "session" then tagged else
              setOptional tagged "firstKeptEntryId" (t.getObjVal? "id").toOption
          | none => tagged
        entries := entries.set! i (erase mapped "firstKeptEntryIndex")
  return entries.toList

def migrateRole (e : Json) : Json :=
  if kind e = "session" then e.setObjVal! "version" (toJson 3)
  else if kind e = "message" && txt (val e "message") "role" == "hookMessage" then
    e.setObjVal! "message" ((val e "message").setObjVal! "role" (toJson "custom"))
  else e

def upgrade (uuid : Nat → String) (v : Int) (rows : List Json) : List Json :=
  if Pure.pdCurrent v then rows else
    let tree := if Pure.pdNeedsTree v then migrateTree uuid rows else rows
    if Pure.pdNeedsRoles v then tree.map migrateRole else tree

structure Opened where
  rows : List Json
  flushed : Bool
  rewrite : Bool
  deriving BEq

/-- None is the nonempty invalid-file exception. The caller supplies the
    fresh header, clock and uuid samples used by the original manager. -/
def openRead (present nonempty : Bool) (fresh : Json) (uuid : Nat → String) (read : Readback) :
    Option Opened :=
  if !present then some ⟨[fresh],false,false⟩ else
    match read.rows with
    | [] => if nonempty then none else some ⟨[fresh],true,true⟩
    | h :: rest =>
      let v := (val h "version").getInt?.toOption.getD 1
      some ⟨upgrade uuid v (h :: rest),true,!Pure.pdCurrent v⟩

def activeRows (rows : List Json) := rows.filter fun e => kind e != "session"

def reopened (millis : String → Json) (rows : List Json) (fuel : Nat) : Option Projection :=
  let entries := activeRows rows
  let last := entries.getLast?
  restore millis (rows.foldl indexEntry (fun _ => none)) last fuel
    (last.elim .empty (fun e => .named (txt e "id")))

def recover (parse : Decoder) (parts : List (List Char)) (present nonempty : Bool)
    (fresh : Json) (uuid : Nat → String) (millis : String → Json) (fuel : Nat) := do
  let disk ← openRead present nonempty fresh uuid (finish parse (chunks parse parts))
  reopened millis disk.rows fuel

theorem open_current (v : Int) (h : Json) (rest : List Json) (uuid : Nat → String)
    (fresh : Json) (nonempty appendLF : Bool) (current : Pure.pdCurrent v = true)
    (version : (val h "version").getInt?.toOption = some v) :
    openRead true nonempty fresh uuid ⟨h :: rest,appendLF⟩ = some ⟨h :: rest,true,false⟩ := by
  simp [openRead, upgrade, current, version]

theorem invalid_nonempty_unchanged (fresh : Json) (uuid : Nat → String) (parse : Decoder) (s : Scan)
    (invalid : ((flush parse s).reverse.head?.any headerOK) = false) :
    finish parse s = {} ∧ openRead true true fresh uuid (finish parse s) = none := by
  have rejected : finish parse s = {} := by
    unfold finish
    simp only [invalid, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rejected,by rw [rejected]; rfl⟩

theorem reopened_last_entry (millis : String → Json) (rows : List Json) (last : Json)
    (entry : kind last ≠ "session") (fuel : Nat) :
    reopened millis (rows ++ [last]) fuel =
      restore millis ((rows ++ [last]).foldl indexEntry (fun _ => none)) (some last) fuel
        (.named (txt last "id")) := by
  simp [reopened, activeRows, entry]

/-- A finite ancestry rank ensures the on-disk default leaf produces an
    actual context, including when the caller supplies no explicit leaf. -/
theorem reopened_finishes (millis : String → Json) (rows : List Json) (last : Json)
    (entry : kind last ≠ "session") (id : txt last "id" ≠ "") (rank : String → Nat)
    (earlier : ∀ k row p, (rows ++ [last]).foldl indexEntry (fun _ => none) k = some row →
      txt row "parentId" ≠ "" →
      (rows ++ [last]).foldl indexEntry (fun _ => none) (txt row "parentId") = some p →
      rank (txt row "parentId") < rank k) :
    ∃ output, reopened millis (rows ++ [last]) (rank (txt last "id")) = some output := by
  rw [reopened_last_entry millis rows last entry]
  apply named_restore_finishes millis _ rank earlier _ id last
  simp [List.foldl_append, indexEntry, entry]

theorem v2_migration (uuid : Nat → String) (h : Json) (rows : List Json) (fresh : Json)
    (version : (val h "version").getInt?.toOption = some 2) (repair : Bool) :
    openRead true true fresh uuid ⟨h :: rows,repair⟩ =
      some ⟨(h :: rows).map migrateRole,true,true⟩ := by
  simp [openRead, upgrade, version, Pure.pdCurrent, Pure.pdNeedsTree, Pure.pdNeedsRoles]

/-- From the actual reader state through current-file handling, index rebuild,
    default leaf and context projection, including settings and retained edits. -/
theorem torn_recovery (parse : Decoder) (parts : List (List Char)) (h : Json) (rows : List Json)
    (tail : List Char) (v : Int) (fresh : Json) (uuid : Nat → String) (millis : String → Json)
    (fuel : Nat) (prefixRead : chunks parse parts = ⟨(h :: rows).reverse,[]⟩)
    (header : headerOK h = true) (current : Pure.pdCurrent v = true)
    (version : (val h "version").getInt?.toOption = some v)
    (clean : '\n' ∉ tail) (incomplete : parse (String.ofList tail) = none) :
    recover parse (parts ++ [tail]) true true fresh uuid millis fuel =
      reopened millis (h :: rows) fuel := by
  have state : chunks parse (parts ++ [tail]) = feed parse ⟨(h :: rows).reverse,[]⟩ tail := by
    simp [chunks, List.foldl_append] at prefixRead ⊢
    rw [prefixRead]
  unfold recover
  rw [state,torn_tail parse _ (by simpa using header) _ clean incomplete,
    open_current v h rows uuid fresh true _ current version]
  rfl

/-- Physical lines and the unfinished tail may be split across arbitrary
    decoder writes. The header and entries below are obtained by parsing
    each delimited line, allowing skipped lines anywhere in the prefix. -/
theorem recover_from_surviving_lines (parse : Decoder) (parts lines : List (List Char))
    (tail : List Char) (h : Json) (rows : List Json) (v : Int)
    (fresh : Json) (uuid : Nat → String) (millis : String → Json) (fuel : Nat)
    (contents : parts.flatten = (lines.map (· ++ ['\n'])).flatten ++ tail)
    (delimited : ∀ l ∈ lines, '\n' ∉ l)
    (accepted : lines.filterMap (fun l => parse (String.ofList l)) = h :: rows)
    (header : headerOK h = true) (current : Pure.pdCurrent v = true)
    (version : (val h "version").getInt?.toOption = some v)
    (clean : '\n' ∉ tail) (incomplete : parse (String.ofList tail) = none) :
    recover parse parts true true fresh uuid millis fuel = reopened millis (h :: rows) fuel := by
  let prefixParts := lines.map (· ++ ['\n'])
  have same : chunks parse parts = chunks parse (prefixParts ++ [tail]) := by
    simp only [chunks, chunk_boundaries, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, contents, prefixParts]
  have prefixRead : chunks parse prefixParts = ⟨(h :: rows).reverse,[]⟩ := by
    simpa [chunks, prefixParts, accepted] using physical_lines parse lines [] delimited
  calc
    _ = recover parse (prefixParts ++ [tail]) true true fresh uuid millis fuel := by
      unfold recover
      rw [same]
    _ = _ := torn_recovery parse prefixParts h rows tail v fresh uuid millis fuel
      prefixRead header current version clean incomplete

end HarnessSecurity.PiDiskRecovery
