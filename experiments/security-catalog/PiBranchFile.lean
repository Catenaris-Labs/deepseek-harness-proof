import Fork

namespace HarnessSecurity.PiBranchFile
open Lean Fork

abbrev Index := String → Option Json

/-- none means the traversal has not yet terminated within the bound. -/
def walk (index : Index) (fuel : Nat) (id : String) : Option (List Json) :=
  if !Pure.piFollowParent id then some [] else
    match index id with
    | none => some []
    | some row => match fuel with
      | 0 => none
      | n+1 => (walk index n (txt row "parentId")).map (row :: ·)

theorem path_local (l r : Index) (scope : String → Prop)
    (agree : ∀ k, scope k → l k = r k)
    (closed : ∀ k row, scope k → l k = some row → scope (txt row "parentId") ∨ txt row "parentId" = "")
    (fuel : Nat) (id : String) (h : scope id ∨ id = "") : walk l fuel id = walk r fuel id := by
  induction fuel generalizing id with
  | zero =>
    rcases h with h | rfl
    · simp only [walk,agree id h]
    · simp [walk,Pure.piFollowParent]
  | succ n ih =>
    rcases h with h | rfl
    · conv_lhs => rw [walk]
      conv_rhs => rw [walk]
      rw [← agree id h]
      cases hr : l id with
      | none => rfl
      | some row => simp only [ih _ (closed _ _ h hr)]
    · simp [walk,Pure.piFollowParent]

structure Copies where
  parent : Json := .null
  pending : List String := []
  replacements : List (String × String) := []
  rows : List Json := []

/-- Update fields of a well-formed session entry, retaining its complete payload. -/
private def setField (row : Json) (key : String) (value : Json) : Json :=
  match row with
  | .obj fields => .obj (fields.insert key value)
  | other => other

def copyEntry (s : Copies) (e : Json) : Copies := Id.run do
  let id := txt e "id"
  if Pure.piSkipBranchRow (kind e) then return {s with pending := id :: s.pending}
  let replacements := s.pending.map (fun k => (k,id)) ++ s.replacements
  let p := setField e "parentId" s.parent
  let first := txt e "firstKeptEntryId"
  let kept := if kind e = "compaction" then
      let target := if first = id then id else (replacements.lookup first).getD first
      setField p "firstKeptEntryId" (toJson target)
    else p
  return {parent := toJson id, replacements, rows := s.rows ++ [kept]}

def indexEntry (index : Index) (e : Json) : Index :=
  if kind e = "session" then index else fun id => if id = txt e "id" then some e else index id

structure Label where
  target : String
  name : String
  time : Json
  deriving BEq

private def updateLabel (labels : List Label) (v : Label) : List Label :=
  match labels with
  | [] => [v]
  | x::xs => if x.target = v.target then v::xs else x::updateLabel xs v

/-- The ordered resolved label map from _buildIndex, including deletions. -/
def indexLabel (labels : List Label) (e : Json) : List Label :=
  if kind e ≠ "label" then labels else
    let key := txt e "targetId"
    let value := txt e "label"
    if value = "" then labels.filter (·.target != key)
    else updateLabel labels ⟨key,value,val e "timestamp"⟩

private theorem restrict_update (keep : String → Bool) (labels : List Label) (v : Label) :
    (updateLabel labels v).filter (fun x => keep x.target) =
    if keep v.target then updateLabel (labels.filter (fun x => keep x.target)) v
    else labels.filter (fun x => keep x.target) := by
  induction labels with
  | nil => cases h : keep v.target <;> simp [updateLabel,h]
  | cons x xs ih =>
    by_cases same : x.target = v.target
    · cases h : keep v.target <;> simp [updateLabel,same,h]
    · cases hx : keep x.target <;> cases hv : keep v.target <;>
        simp [updateLabel,same,hx,hv,ih]

def labelEvent (keep : String → Bool) (e : Json) := kind e == "label" && keep (txt e "targetId")

private theorem restrict_step (keep : String → Bool) (labels : List Label) (e : Json) :
    (indexLabel labels e).filter (fun x => keep x.target) =
    if labelEvent keep e then indexLabel (labels.filter (fun x => keep x.target)) e
    else labels.filter (fun x => keep x.target) := by
  by_cases tag : kind e = "label"
  · by_cases empty : txt e "label" = ""
    · cases h : keep (txt e "targetId")
      · simp [indexLabel,labelEvent,tag,empty,h]
        apply List.filter_congr
        intro x _
        by_cases k : x.target = txt e "targetId" <;> simp [k,h]
      · simp [indexLabel,labelEvent,tag,empty,h,Bool.and_comm]
    · simp [indexLabel,labelEvent,tag,empty,restrict_update]
  · simp [indexLabel,labelEvent,tag]

theorem label_history_local (keep : String → Bool) (rows : List Json) (initial : List Label) :
    (rows.foldl indexLabel initial).filter (fun x => keep x.target) =
    (rows.filter (labelEvent keep)).foldl indexLabel (initial.filter (fun x => keep x.target)) := by
  induction rows generalizing initial with
  | nil => rfl
  | cons e es ih =>
    cases h : labelEvent keep e <;> simp [h,ih,restrict_step]

def selected (path : List Json) (labels : List Label) : List Label :=
  let ids := ((path.foldl copyEntry {}).rows).map (txt · "id")
  labels.filter (fun x => ids.contains x.target)

theorem label_targets_on_path (path : List Json) (labels : List Label) (x : Label)
    (h : x ∈ selected path labels) : x.target ∈ (path.foldl copyEntry {}).rows.map (txt · "id") := by
  simpa [selected] using (List.mem_filter.mp h).2

structure Context where
  cwd : String
  previousFile : String
  time : String
  sessionId : String
  labelId : Nat → List String → String

private def labelRows (c : Context) (labels : List Label) (ids : List String)
    (parent : Json) (i : Nat) : List Json := match labels with
  | [] => []
  | x::xs =>
    let id := c.labelId i ids
    let row := obj [("type",toJson "label"),("id",toJson id),("parentId",parent),("timestamp",x.time),
      ("targetId",toJson x.target),("label",toJson x.name)]
    row :: labelRows c xs (ids ++ [id]) (toJson id) (i+1)

structure File where
  rows : List Json
  flushed : Bool

/-- Default persistent mode. fresh IDs and time are sampled inputs. -/
def assemble (c : Context) (path : List Json) (labels : List Label) : File :=
  let header := obj [("type",toJson "session"),("version",toJson Pure.piFileVersion),("id",toJson c.sessionId),
    ("timestamp",toJson c.time),("cwd",toJson c.cwd),("parentSession",toJson c.previousFile)]
  let copied := (path.foldl copyEntry {}).rows
  let ids := copied.map (txt · "id")
  let parent := match ids.getLast? with
    | none => Json.null
    | some s => if s = "" then Json.null else toJson s
  let rows := header :: copied ++ labelRows c (selected path labels) ids parent 0
  ⟨rows,rows.any (fun e => Pure.piIsConversation (kind e) (txt (val e "message") "role"))⟩

def create (c : Context) (index : Index) (fuel : Nat) (id : String) (labels : List Label) : Option File := do
  let back ← walk index fuel id
  if back.isEmpty then none else some (assemble c back.reverse labels)

theorem branch_file_private (c : Context) (l r : Index) (scope : String → Prop)
    (agree : ∀ k, scope k → l k = r k)
    (closed : ∀ k row, scope k → l k = some row → scope (txt row "parentId") ∨ txt row "parentId" = "")
    (n : Nat) (id : String) (inside : scope id ∨ id = "") (a b : List Label)
    (sameLabels : ∀ back, walk l n id = some back → selected back.reverse a = selected back.reverse b) :
    create c l n id a = create c r n id b := by
  unfold create
  rw [← path_local l r scope agree closed n id inside]
  cases h : walk l n id with
  | none => rfl
  | some back => simp [assemble,sameLabels back h]

/-- Raw source-file version: only label operations on retained IDs need agree.
The complete raw histories, including other labels, may differ. -/
theorem source_files_private (c : Context) (a b : List Json) (scope : String → Prop)
    (agree : ∀ k, scope k → a.foldl indexEntry (fun _ => none) k = b.foldl indexEntry (fun _ => none) k)
    (closed : ∀ k row, scope k → a.foldl indexEntry (fun _ => none) k = some row →
      scope (txt row "parentId") ∨ txt row "parentId" = "")
    (n : Nat) (id : String) (inside : scope id ∨ id = "")
    (sameHistory : ∀ back, walk (a.foldl indexEntry (fun _ => none)) n id = some back →
      let ids := (back.reverse.foldl copyEntry {}).rows.map (txt · "id")
      a.filter (labelEvent ids.contains) = b.filter (labelEvent ids.contains)) :
    create c (a.foldl indexEntry (fun _ => none)) n id (a.foldl indexLabel []) =
    create c (b.foldl indexEntry (fun _ => none)) n id (b.foldl indexLabel []) := by
  apply branch_file_private c _ _ scope agree closed n id inside
  intro back path
  unfold selected
  rw [label_history_local,label_history_local,sameHistory back path]

theorem file_written_iff_conversation (c : Context) (path : List Json) (labels : List Label) :
    (assemble c path labels).flushed = true ↔ ∃ e ∈ (assemble c path labels).rows,
      kind e = "message" ∧ (txt (val e "message") "role" = "user" ∨ txt (val e "message") "role" = "assistant") := by
  change (assemble c path labels).rows.any (fun e => Pure.piIsConversation (kind e) (txt (val e "message") "role")) = true ↔ _
  simp only [List.any_eq_true,Pure.piIsConversation,decide_eq_true_eq]

end HarnessSecurity.PiBranchFile
