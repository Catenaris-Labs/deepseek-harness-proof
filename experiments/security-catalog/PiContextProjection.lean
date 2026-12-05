import PiBranchFile
import «PiContextProgram.types»

namespace HarnessSecurity.PiContextProjection
open Lean Fork PiBranchFile

inductive Leaf where
  | empty
  | latest
  | named (id : String)

/-- The fallback uses the physical last entry, including on a missing named leaf. -/
def start (index : Index) (last : Option Json) : Leaf → Option Json
  | .empty => none
  | .latest => last
  | .named id => if id = "" then last else (index id).orElse fun _ => last

def ancestry (index : Index) (last : Option Json) (fuel : Nat) (leaf : Leaf) :
    Option (List Json) := do
  let some e := start index last leaf | return []
  let parents ← walk index fuel (txt e "parentId")
  return (e :: parents).reverse

private def role (e : Json) := txt (val e "message") "role"

/-- Keep from firstKeptEntryId up to the latest checkpoint, skipping system
    messages in that retained prefix. Entries after the checkpoint are kept whole. -/
def retain (path : List Json) : List Json := Id.run do
  let some checkpoint := path.reverse.find? (fun e => kind e == "compaction") | return path
  let before := path.takeWhile (fun e => txt e "id" != txt checkpoint "id")
  let cut := path.drop before.length
  if cut.isEmpty then return path
  let kept := before.dropWhile (fun e => txt e "id" != txt checkpoint "firstKeptEntryId")
  return checkpoint :: (kept.filter (fun e => Pure.pcKeep true (kind e) (role e))) ++ cut.drop 1

private def setContent (m c : Json) := Json.setObjVal! m "content" c

/-- Summary timestamps use the host's Date conversion. Session rows are
    well-typed JSON objects; omitted custom details stay omitted. -/
def messagesFor (millis : String → Json) (e : Json) : List Json := Id.run do
  let m := val e "message"
  let t := millis (txt e "timestamp")
  match kind e with
  | "message" =>
    if val m "content" == .null then
      if role e == "system" then return [setContent m (toJson "")]
      if ["assistant","user","toolResult"].contains (role e) then return [setContent m (.arr #[])]
    return [m]
  | "custom_message" =>
    let c := val e "content"
    let details := (e.getObjVal? "details").toOption.toList.map fun v => ("details",v)
    return [obj ([("role",toJson "custom"),("timestamp",t),("customType",val e "customType"),
      ("content",if c == .null then .arr #[] else c),("display",val e "display")] ++ details)]
  | "branch_summary" =>
    if txt e "summary" == "" then return []
    return [obj [("role",toJson "branchSummary"),("timestamp",t),("summary",val e "summary"),("fromId",val e "fromId")]]
  | "compaction" =>
    let header := val e "systemMessage"
    let summary := obj [("role",toJson "compactionSummary"),("timestamp",t),("summary",val e "summary"),
      ("tokensBefore",val e "tokensBefore")]
    return if header == .null then [summary] else [header,summary]
  | _ => return []

def applyEdit (edit : Option Json) (messages : List Json) : List Json := Id.run do
  let some e := edit | return messages
  let replacement := val e "replacement"
  if let .null := replacement then return []
  let content := val replacement "content"
  return messages.map fun m =>
    let r := txt m "role"
    if Pure.pcOriginal r then m else
      let c := if Pure.pcWrapText r content.getStr?.isOk then
          toJson [obj [("type",toJson "text"),("text",content)]] else content
      setContent m c

private def modelOf (m : Json) (idField : String) :=
  obj (([("provider","provider"),("modelId",idField)] : List (String × String)).filterMap
    fun (k,key) => (m.getObjVal? key).toOption.map fun v => (k,v))

def settings (path : List Json) : Json × Json :=
  path.foldl (fun (thinking,model) e =>
    match kind e with
    | "thinking_level_change" => (val e "thinkingLevel",model)
    | "model_change" => (thinking,modelOf e "modelId")
    | "message" => (thinking,if role e == "assistant" then modelOf (val e "message") "model" else model)
    | _ => (thinking,model)) (toJson "off",.null)

structure Projection where
  entries : List (Json × List Json)
  thinking : Json
  model : Json
  deriving BEq

def latestEdit (rows : List Json) (id : String) :=
  rows.reverse.find? fun e => kind e == "context_edit" && txt e "targetId" == id

def projectPath (millis : String → Json) (path : List Json) : Projection :=
  let selected := retain path
  let (thinking,model) := settings path
  let entries := selected.zipIdx.map fun (e,i) =>
    (e,if kind e == "compaction" && i > 0 then []
       else applyEdit (latestEdit selected (txt e "id")) (messagesFor millis e))
  ⟨entries,thinking,model⟩

def restore (millis : String → Json) (index : Index) (last : Option Json) (fuel : Nat)
    (leaf : Leaf) := (ancestry index last fuel leaf).map (projectPath millis)

def asJson (p : Projection) := obj [("entries",toJson (p.entries.map fun (e,ms) =>
  obj [("sourceEntry",e),("messages",toJson ms)])),("messages",toJson (p.entries.flatMap Prod.snd)),
  ("thinkingLevel",p.thinking),("model",p.model)]

/-- An existing named leaf fixes its own history. Even the physical last row
    may change between the two files. Only the reachable index keys must agree. -/
theorem named_leaf_private (millis : String → Json) (l r : Index) (scope : String → Prop)
    (agree : ∀ k, scope k → l k = r k)
    (closed : ∀ k row, scope k → l k = some row → scope (txt row "parentId") ∨ txt row "parentId" = "")
    (id : String) (nonempty : id ≠ "") (inside : scope id) (e : Json) (found : l id = some e)
    (lastL lastR : Option Json) (fuel : Nat) :
    restore millis l lastL fuel (.named id) = restore millis r lastR fuel (.named id) := by
  have right : r id = some e := (agree id inside).symm.trans found
  simp [restore, ancestry, start, nonempty, found, right,
    path_local l r scope agree closed fuel _ (closed id e inside found)]

private theorem outside_fold (i : Index) (rows : List Json) (key : String)
    (outside : ∀ e ∈ rows, key ≠ txt e "id") :
    (rows.foldl indexEntry i) key = i key := by
  induction rows generalizing i with
  | nil => rfl
  | cons e es ih =>
    have tail : ∀ x ∈ es, key ≠ txt x "id" := fun x hx => outside x (List.mem_cons_of_mem _ hx)
    rw [List.foldl_cons, ih _ tail]
    by_cases h : kind e = "session" <;> simp [indexEntry, h, outside e (by simp)]

/-- Appending sibling rows can change the default leaf and can introduce edits
    targeting an active message. Neither changes a projection explicitly
    requested for the original leaf if no ancestor ID is overwritten. -/
theorem append_siblings_private (millis : String → Json) (rows extra : List Json)
    (scope : String → Prop) (id : String) (nonempty : id ≠ "") (inside : scope id)
    (e : Json) (found : rows.foldl indexEntry (fun _ => none) id = some e)
    (closed : ∀ k row, scope k → rows.foldl indexEntry (fun _ => none) k = some row →
      scope (txt row "parentId") ∨ txt row "parentId" = "")
    (outside : ∀ x ∈ extra, ¬ scope (txt x "id")) (fuel : Nat) :
    restore millis (rows.foldl indexEntry (fun _ => none)) rows.getLast? fuel (.named id) =
    restore millis ((rows ++ extra).foldl indexEntry (fun _ => none))
      (rows ++ extra).getLast? fuel (.named id) := by
  rw [List.foldl_append]
  apply named_leaf_private millis _ _ scope _ closed id nonempty inside e found
  intro k hk
  exact (outside_fold _ _ _ (fun x hx he => outside x hx (he ▸ hk))).symm

/-- In an acyclic session, give each indexed row a natural-number rank
    strictly greater than its indexed parent. Fuel then suffices to return
    a real projection, so equality of restores cannot hide two timeouts. -/
theorem walk_finishes (i : Index) (rank : String → Nat)
    (earlier : ∀ k row p, i k = some row → txt row "parentId" ≠ "" →
      i (txt row "parentId") = some p → rank (txt row "parentId") < rank k)
    (fuel : Nat) (id : String)
    (bound : id ≠ "" → ∀ e, i id = some e → rank id < fuel) :
    ∃ rows, walk i fuel id = some rows := by
  induction fuel generalizing id with
  | zero =>
    by_cases empty : id = ""
    · subst id
      exact ⟨[],by simp [walk,Pure.piFollowParent]⟩
    cases h : i id with
    | none => exact ⟨[],by simp [walk,Pure.piFollowParent,empty,h]⟩
    | some e => exact False.elim (Nat.not_lt_zero _ (bound empty e h))
  | succ n ih =>
    by_cases empty : id = ""
    · subst id
      exact ⟨[],by simp [walk,Pure.piFollowParent]⟩
    cases h : i id with
    | none => exact ⟨[],by simp [walk,Pure.piFollowParent,empty,h]⟩
    | some e =>
      have enough := bound empty e h
      obtain ⟨tail,done⟩ := ih (txt e "parentId") (fun hp p present =>
        Nat.lt_of_lt_of_le (earlier id e p h hp present) (Nat.lt_succ_iff.mp enough))
      exact ⟨e :: tail,by simp [walk,Pure.piFollowParent,empty,h,done]⟩

theorem named_restore_finishes (millis : String → Json) (i : Index) (rank : String → Nat)
    (earlier : ∀ k row p, i k = some row → txt row "parentId" ≠ "" →
      i (txt row "parentId") = some p → rank (txt row "parentId") < rank k)
    (id : String) (nonempty : id ≠ "") (e : Json) (found : i id = some e)
    (last : Option Json) : ∃ output, restore millis i last (rank id) (.named id) = some output := by
  obtain ⟨parents,done⟩ := walk_finishes i rank earlier (rank id) (txt e "parentId")
    (fun hp p present => earlier id e p found hp present)
  simp [restore,ancestry,start,nonempty,found,done]

theorem explicit_empty (millis : String → Json) (i : Index) (last : Option Json) (fuel : Nat) :
    restore millis i last fuel .empty = some ⟨[],toJson "off",.null⟩ := by rfl

theorem missing_uses_latest (millis : String → Json) (i : Index) (last : Option Json)
    (id : String) (unknown : i id = none) (fuel : Nat) :
    restore millis i last fuel (.named id) = restore millis i last fuel .latest := by
  by_cases h : id = "" <;> simp [restore, ancestry, start, h, unknown]

theorem last_matching_edit_wins (rows : List Json) (id : String) (e : Json)
    (tag : kind e = "context_edit") (target : txt e "targetId" = id) :
    latestEdit (rows ++ [e]) id = some e := by
  simp [latestEdit, tag, target]

theorem another_target_preserves_edit (rows : List Json) (id : String) (e : Json)
    (other : txt e "targetId" ≠ id) :
    latestEdit (rows ++ [e]) id = latestEdit rows id := by
  simp [latestEdit, other]

theorem retained_delete_silences (edits : List Json) (id : String) (edit : Json)
    (chosen : latestEdit edits id = some edit) (drop : val edit "replacement" = .null)
    (messages : List Json) : applyEdit (latestEdit edits id) messages = [] := by
  rw [chosen]
  simp only [applyEdit, drop]
  rfl

end HarnessSecurity.PiContextProjection
