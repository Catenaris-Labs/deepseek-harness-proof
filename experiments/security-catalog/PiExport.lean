import PiBranchFile
import JsText
import PiExportData
import «PiExportProgram.types»

namespace HarnessSecurity.PiExport
open Lean Fork PiBranchFile

/-- Parsed /export argument over Unicode scalar strings. A closing quote
terminates the path even when the command has trailing text. -/
def argument (text : String) : Option String := do
  let commandStart := "/export "
  guard (text.startsWith commandStart)
  let chars := ((text.drop commandStart.length).toString.toList).dropWhile JsText.whitespace
  let first :: rest := chars | none
  if first == '"' || first == Char.ofNat 39 then
    guard (rest.contains first)
    return String.ofList (rest.takeWhile (· != first))
  return String.ofList (chars.takeWhile (fun c => !JsText.whitespace c))

/-- Observation at /export after the command argument parser returns. -/
def selectsJsonl (out : Option String) := (out.getD "").endsWith PiExportData.jsonlSuffix

structure Header where
  id : String
  stamp : String
  cwd : String

def newHeader (h : Header) := PiExportData.header Pure.piFileVersion h.id h.stamp h.cwd

/-- Well-formed session rows are JSON objects with string IDs. The native
serializer copies every own field, replacing only the immediately preceding parent. -/
def reparent (parent : Json) : List Json → List Json
  | [] => []
  | row :: rest => row.setObjVal! "parentId" parent :: reparent (val row "id") rest

theorem reparent_at (rows : List Json) (parent row : Json) (i : Nat) (hit : rows[i]? = some row) :
    (reparent parent rows)[i]? = some (row.setObjVal! "parentId"
      (match i with | 0 => parent | j+1 => val (rows[j]?.getD .null) "id")) := by
  induction rows generalizing parent i with
  | nil => simp at hit
  | cons first rest ih =>
    cases i with
    | zero => simp at hit; subst row; rfl
    | succ j =>
      cases j with
      | zero => exact ih (val first "id") 0 hit
      | succ k => exact ih (val first "id") (k+1) hit

/-- none is an unfinished ancestor walk. The public exportToJsonl entry
does not pass the optional share-only trailing-entry callback. -/
def jsonl (h : Header) (rows : List Json) (leaf : String) (fuel : Nat) : Option (List Json) :=
  (walk (rows.foldl indexEntry (fun _ => none)) fuel leaf).map fun back =>
    newHeader h :: reparent .null back.reverse

theorem jsonl_path_private (h : Header) (a b : List Json) (leaf : String) (fuel : Nat) (scope : String → Prop)
    (agree : ∀ k, scope k → a.foldl indexEntry (fun _ => none) k = b.foldl indexEntry (fun _ => none) k)
    (closed : ∀ k row, scope k → a.foldl indexEntry (fun _ => none) k = some row →
      scope (txt row "parentId") ∨ txt row "parentId" = "") (inside : scope leaf ∨ leaf = "") :
    jsonl h a leaf fuel = jsonl h b leaf fuel := by
  unfold jsonl
  rw [path_local _ _ scope agree closed fuel leaf inside]

def entries (rows : List Json) := rows.filter (fun row => Pure.peEntry (kind row))

def toolView (tool : Json) := obj (PiExportData.toolFields.filterMap fun key =>
  ((tool.getObjVal? key).toOption).map (key,·))

structure Extras where
  prompt : Option String := none
  tools : Option (List Json) := none
  /-- Nonempty public output of the renderer when present. -/
  rendered : Option Json := none

def maybeField {α : Type} (k : String) (f : α → Json) (value : Option α) :=
  (value.map (fun v => (k,f v))).toList

/-- Parsed contents of the base64 session-data element. Includes all
non-header entries in file order, including labels and entries on other branches. -/
def payload (rows : List Json) (leaf : Option String) (x : Extras) :=
  obj ([("header",(rows.find? (fun r => Pure.peHeader (kind r))).getD .null),
    ("entries",Json.arr (entries rows).toArray),("leafId",toJson leaf)] ++
    maybeField "systemPrompt" toJson x.prompt ++ maybeField "tools" (fun ts => Json.arr (ts.map toolView).toArray) x.tools ++
    maybeField "renderedTools" id x.rendered)

theorem html_entries (rows : List Json) (leaf : Option String) (x : Extras) :
    (payload rows leaf x).getObjVal? "entries" = .ok (.arr (entries rows).toArray) := by
  obtain ⟨p,t,r⟩ := x
  cases p <;> cases t <;> cases r <;> rfl

theorem html_prompt (rows : List Json) (leaf : Option String) (x : Extras) :
    ((payload rows leaf x).getObjVal? "systemPrompt").toOption = x.prompt.map toJson := by
  obtain ⟨p,t,r⟩ := x
  cases p <;> cases t <;> cases r <;> rfl

theorem html_tools (rows : List Json) (leaf : Option String) (x : Extras) :
    ((payload rows leaf x).getObjVal? "tools").toOption =
      x.tools.map (fun ts => Json.arr (ts.map toolView).toArray) := by
  obtain ⟨p,t,r⟩ := x
  cases p <;> cases t <;> cases r <;> rfl

theorem html_distinguishes_rows (left right : List Json) (a b : Option String) (x y : Extras)
    (diff : entries left ≠ entries right) : payload left a x ≠ payload right b y := by
  intro eq
  have same := congrArg (fun j : Json => j.getObjVal? "entries") eq
  rw [html_entries,html_entries] at same
  exact diff (by simpa using same)

theorem html_entry_iff (rows : List Json) (row : Json) :
    row ∈ entries rows ↔ row ∈ rows ∧ kind row ≠ "session" := by
  simp [entries,Pure.peEntry]

/-- Changing tool implementation-only fields does not change the exported declaration. -/
theorem tool_private (a b : Json)
    (same : ∀ k ∈ PiExportData.toolFields, a.getObjVal? k = b.getObjVal? k) : toolView a = toolView b := by
  unfold toolView
  have fields : ∀ ks : List String, (∀ k ∈ ks, a.getObjVal? k = b.getObjVal? k) →
      ks.filterMap (fun k => ((a.getObjVal? k).toOption).map (k,·)) =
      ks.filterMap (fun k => ((b.getObjVal? k).toOption).map (k,·)) := by
    intro ks
    induction ks with
    | nil => simp
    | cons key rest ih =>
      intro eq
      simp only [List.filterMap_cons,eq key (by simp),ih (fun k hk => eq k (by simp [hk]))]
  rw [fields _ same]

/-- The public transcript, header, prompt and renderer outputs are held fixed.
The two tool lists may differ arbitrarily outside their exported fields. -/
theorem html_private (a b : List Json) (leaf : Option String) (x y : Extras)
    (head : a.find? (fun r => Pure.peHeader (kind r)) = b.find? (fun r => Pure.peHeader (kind r)))
    (rows : entries a = entries b) (p : x.prompt = y.prompt) (r : x.rendered = y.rendered)
    (tools : x.tools.map (List.map toolView) = y.tools.map (List.map toolView)) :
    payload a leaf x = payload b leaf y := by
  obtain ⟨xp,xt,xr⟩ := x
  obtain ⟨yp,yt,yr⟩ := y
  dsimp at p r tools
  subst yp; subst yr
  cases xt <;> cases yt <;> simp_all [payload,maybeField]

inductive Output where
  | lines (rows : List Json)
  | page (data : Json)
  deriving BEq

def command (out : Option String) (h : Header) (rows : List Json) (leaf : Option String)
    (fuel : Nat) (fileOnDisk : Bool) (x : Extras) : Option Output :=
  if selectsJsonl out then (jsonl h rows (leaf.getD "") fuel).map .lines
  else if fileOnDisk then some (.page (payload rows leaf x)) else none

theorem command_scope (out : Option String) (h : Header) (rows : List Json) (leaf : Option String)
    (fuel : Nat) (fileOnDisk : Bool) (x : Extras) (page : Json) :
    command out h rows leaf fuel fileOnDisk x = some (.page page) ↔
    selectsJsonl out = false ∧ fileOnDisk = true ∧ page = payload rows leaf x := by
  cases c : selectsJsonl out <;> cases fileOnDisk <;> cases j : jsonl h rows (leaf.getD "") fuel <;>
    simp [command,c,j,eq_comm]

theorem jsonl_content_iff (text : String) (h : Header) (rows lines : List Json) (leaf : Option String)
    (fuel : Nat) (disk : Bool) (x : Extras) :
    command (argument text) h rows leaf fuel disk x = some (.lines lines) ↔
    selectsJsonl (argument text) = true ∧ ∃ back,
      walk (rows.foldl indexEntry (fun _ => none)) fuel (leaf.getD "") = some back ∧
      lines = newHeader h :: reparent .null back.reverse := by
  cases route : selectsJsonl (argument text) <;> cases disk <;>
    cases path : walk (rows.foldl indexEntry (fun _ => none)) fuel (leaf.getD "") <;>
    simp [command,jsonl,route,path,eq_comm]

/-- End-to-end comparison at the export command. Off-path rows may change
arbitrarily while the active path remains closed and agrees. A changed
non-header history is observable in the default on-disk HTML export. -/
theorem export_scope_by_format (text : String) (h : Header) (a b : List Json)
    (leaf : Option String) (fuel : Nat) (disk : Bool) (x y : Extras) (scope : String → Prop)
    (agree : ∀ k, scope k → a.foldl indexEntry (fun _ => none) k = b.foldl indexEntry (fun _ => none) k)
    (closed : ∀ k row, scope k → a.foldl indexEntry (fun _ => none) k = some row →
      scope (txt row "parentId") ∨ txt row "parentId" = "") (inside : scope (leaf.getD "") ∨ leaf.getD "" = "") :
    (selectsJsonl (argument text) = true →
      command (argument text) h a leaf fuel disk x = command (argument text) h b leaf fuel disk y) ∧
    (selectsJsonl (argument text) = false → disk = true → entries a ≠ entries b →
      command (argument text) h a leaf fuel disk x ≠ command (argument text) h b leaf fuel disk y) := by
  constructor
  · intro route
    simp [command,route,jsonl_path_private h a b _ fuel scope agree closed inside]
  · intro route onDisk different
    simpa [command,route,onDisk] using html_distinguishes_rows a b leaf leaf x y different

end HarnessSecurity.PiExport
