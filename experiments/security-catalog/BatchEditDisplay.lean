import ApprovalDisplay
import BatchAdmission
import SnapshotIsolation

namespace HarnessSecurity.BatchEditDisplay
open Lean ApprovalDisplay BatchAdmission

/-- JSON.parse is shared by the batch and by the browser. The caller of the
    theorem specifies the host decoder, including failures. -/
def planned (decode : Decode) (block : Block) :=
  inputOf decode (Json.mkObj []) Json.str none none 0 block

private def field (v : Json) (k : String) := (v.getObjVal? k).toOption

private def requiredString (v : Json) (k : String) : Option String := do
  let x ← field v k
  x.getStr?.toOption

private def optionalField (v : Json) (k : String) (read : Json → Option α) : Option (Option α) :=
  match field v k with
  | none => some none
  | some x => (read x).map some

/-- Projection of the six native edit arguments after lossless copying. Tool
    visibility, schema admission, escalation and value constraints are handled
    by the execution proofs. This projection only reads these field types. -/
def editFields (v : Json) : Option ApprovedEdit.Args := do
  let path ← requiredString v "file_path"
  let old ← requiredString v "old_string"
  let newText ← requiredString v "new_string"
  let all ← optionalField v "replace_all" (fun x => x.getBool?.toOption)
  let mode ← optionalField v "sandbox_permissions" (fun x => x.getStr?.toOption)
  let why ← optionalField v "justification" (fun x => x.getStr?.toOption)
  return ⟨path,old,newText,all,mode,why⟩

def capture (decode : Decode) (block : Block) (agent signal : String) (token : Nat) :
    Option (ApprovalBinding.Capture ApprovedEdit.Args) := do
  let input := planned decode block
  let args ← editFields input.args
  return ⟨agent,signal,input.name,input.callId,token,args⟩

/-- Only the standalone running-call layout branch. The seen set is computed
    before iterating the running calls. Previously rendered assistant steps or
    settled records can suppress this branch for the same public ID. -/
def runningCell (logging : Bool) (seen : List String) (atStart : Block) (index : Nat) : Option Cell :=
  if logging && !Pure.avSkipRunning "start" (seen.contains atStart.id) then
    some ⟨"tool",some atStart.id,none,none,index,some atStart.raw⟩
  else none

private theorem fields_scope (v : Json) (args : ApprovedEdit.Args) (h : editFields v = some args) :
    optionalField v "replace_all" (fun x => x.getBool?.toOption) = some args.all := by
  simp only [editFields,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,a,ha,_,_,_,_,rfl⟩ := h
  exact ha

/-- The batch input is parsed at planning time. The session appends the block's
    raw text again when the individual call starts. Only equality of these two
    source reads is required, even if the public ID occurs elsewhere. -/
theorem captured_scope (decode : Decode) (b : Block) (agent signal : String) (token : Nat)
    (cap : ApprovalBinding.Capture ApprovedEdit.Args) (ok : capture decode b agent signal token = some cap) :
    cap.callId = b.id ∧ cap.tool = b.name ∧ argumentScope decode b.raw = some cap.args.all := by
  simp only [capture,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨args,fields,rfl⟩ := ok
  refine ⟨rfl,rfl,?_⟩
  by_cases empty : b.raw = ""
  · have fail : editFields (Json.mkObj []) = none := rfl
    simp [planned,inputOf,Pure.baHasRaw,empty,fail] at fields
  · cases parsed : decode b.raw with
    | none =>
      have fail : editFields (.str b.raw) = none := rfl
      simp [planned,inputOf,Pure.baHasRaw,empty,parsed,fail] at fields
    | some v =>
      have h : editFields v = some args := by simpa [planned,inputOf,Pure.baHasRaw,empty,parsed] using fields
      have flag := fields_scope v args h
      cases v with
      | obj o =>
        have obj : (Json.obj o).getObj?.isOk = true := rfl
        simp only [argumentScope,parsed,Option.any_some,obj,ite_true,property]
        change (match field (.obj o) "replace_all" with
          | none => some none | some (.bool bit) => some (some bit) | _ => none) = some args.all
        unfold optionalField at flag
        cases read : field (.obj o) "replace_all" with
        | none => simpa only [read] using flag
        | some x => rw [read] at flag; cases x <;> exact flag
      | _ => change none = some args at h; cases h

theorem published_scope_from_batch (xs : List (ApprovalLifetime.Action ApprovedEdit.Args))
    (claims : List ApprovedEdit.Claim) (dispatch : ApprovedEdit.Claim → Waterfall.Dispatch)
    (run : ApprovedEdit.Claim → ApprovedEdit.Run) (c : ApprovedEdit.Claim) (effect : FileMutation.Effect)
    (order : claims.Perm (ApprovalLifetime.history xs (fun _ => ⟨0,none⟩)))
    (published : (c,effect) ∈ ApprovedEdit.publications claims dispatch run)
    (decode : Decode) (b atStart : Block) (agent signal : String) (token index : Nat)
    (ok : capture decode b agent signal token = some c.2.capture)
    (raw : atStart.raw = b.raw) (id : atStart.id = b.id)
    (logging : Bool) (seen : List String) (f t : Cell)
    (derived : runningCell logging seen atStart index = some t)
    (atFocus rows streaming : List Cell)
    (first : First (fun x => x.callId == some b.id) atFocus f)
    (selected : First (fun x => recordKey x == recordKey f) rows t)
    (stable : ∀ x ∈ streaming, x.index ≠ t.index) :
    t.callId = some c.2.capture.callId ∧ c.2 ∈ ApprovalLifetime.installations c.1 xs ⟨0,none⟩ ∧
    ∃ path file after op, (run c).view.read path = some file ∧
      effect = .put op path (FileMutation.restore file.crlf after) ∧
      (1 < (file.text.splitOn (FileMutation.normalize c.2.capture.args.oldText)).length - 1 →
        (inspect c.2.capture.callId atFocus rows streaming).bind (explicitScope decode) = some true) := by
  obtain ⟨cid,_,scope⟩ := captured_scope decode b agent signal token _ ok
  simp only [runningCell] at derived
  split at derived <;> cases derived
  exact ⟨by simp [cid,id],multiple_matches_visible xs claims dispatch run c effect order published
    atFocus rows streaming f _ (cid ▸ first) selected stable decode b.raw (by simp [raw]) scope⟩

/-- Fields relevant to tool admission from finalized assistant content. Other
    block types are retained in the source list so position is not confused
    with the position of the tool within the batch. -/
structure Content where
  tag : String
  block : Block

def batchOf (content : List Content) : List Block :=
  content.filterMap fun c => if Pure.avAgentTool c.tag then some c.block else none

def assistantInputs (content : List Content) : List (String × String) :=
  content.filterMap fun c =>
    let kind := if c.tag = "tool-call" then "tool-call" else "other"
    if Pure.avAssistantSkip kind then none else some (c.block.id,c.block.raw)

theorem final_message_inputs (content : List Content) :
    assistantInputs content = (batchOf content).map (fun b => (b.id,b.raw)) := by
  induction content with
  | nil => rfl
  | cons c cs ih =>
    by_cases tool : c.tag = "tool-call" <;>
      simp [assistantInputs,batchOf,Pure.avAgentTool,Pure.avAssistantSkip,tool] at ih ⊢ <;> exact ih

/-- Successful stream-finish branch of Agent.step. A duplicate settles an
    attempt before the final-message append. A token-limited finish can settle
    a final message containing tool blocks without submitting a tool batch. -/
def disposition (content : List Content) (finish : String) : Bool × Option (List Block) :=
  let calls := batchOf content
  if (ExecutorEntry.duplicate (calls.map Block.id)).isSome then (false,none)
  else (true,if Pure.avAtTokenLimit finish || calls.isEmpty then none else some calls)

theorem final_ids_unique (content : List Content) (finish : String) :
    (disposition content finish).1 = true ↔ ((assistantInputs content).map Prod.fst).Nodup := by
  rw [final_message_inputs,List.map_map]
  change _ ↔ ((batchOf content).map Block.id).Nodup
  rw [← ExecutorEntry.batch_ids_unique]
  dsimp only [disposition]
  cases ExecutorEntry.duplicate ((batchOf content).map Block.id) <;> simp

theorem submitted_iff (content : List Content) (finish : String) (batch : List Block) :
    (disposition content finish).2 = some batch ↔
      ((batchOf content).map Block.id).Nodup ∧ finish ≠ "max-tokens" ∧
      (batchOf content).isEmpty = false ∧ batchOf content = batch := by
  rw [← ExecutorEntry.batch_ids_unique]
  dsimp only [disposition]
  cases ExecutorEntry.duplicate ((batchOf content).map Block.id) <;>
    by_cases limited : finish = "max-tokens" <;> cases (batchOf content).isEmpty <;>
    simp [Pure.avAtTokenLimit,limited]

def assistantCell (content : List Content) (rank index : Nat) : Option Cell := do
  let (id,raw) ← (assistantInputs content)[rank]?
  return ⟨"tool",some id,none,none,index,some raw⟩

/-- Both projections observe the same finalized assistant message, an ordered
    input value. Other messages/streaming updates are still checked by the
    actual inspector selection. The displayed ordinal only counts tool blocks;
    the layout supplies the final cell index, possibly shifted by subcalls. -/
theorem final_message_published (content : List Content) (finish : String) (batch : List Block)
    (sent : (disposition content finish).2 = some batch) (rank index : Nat) (b : Block)
    (source : batch[rank]? = some b)
    (xs : List (ApprovalLifetime.Action ApprovedEdit.Args)) (claims : List ApprovedEdit.Claim)
    (dispatch : ApprovedEdit.Claim → Waterfall.Dispatch) (run : ApprovedEdit.Claim → ApprovedEdit.Run)
    (c : ApprovedEdit.Claim) (effect : FileMutation.Effect)
    (order : claims.Perm (ApprovalLifetime.history xs (fun _ => ⟨0,none⟩)))
    (published : (c,effect) ∈ ApprovedEdit.publications claims dispatch run)
    (decode : Decode) (agent signal : String) (token : Nat)
    (ok : capture decode b agent signal token = some c.2.capture)
    (atFocus rows streaming : List Cell) (f t : Cell) (cell : assistantCell content rank index = some t)
    (first : First (fun x => x.callId == some b.id) atFocus f)
    (selected : First (fun x => recordKey x == recordKey f) rows t)
    (stable : ∀ x ∈ streaming, x.index ≠ t.index) :
    t.input = some b.raw ∧ c.2 ∈ ApprovalLifetime.installations c.1 xs ⟨0,none⟩ ∧
    ∃ path file after op, (run c).view.read path = some file ∧
      effect = .put op path (FileMutation.restore file.crlf after) ∧
      (1 < (file.text.splitOn (FileMutation.normalize c.2.capture.args.oldText)).length - 1 →
        (inspect c.2.capture.callId atFocus rows streaming).bind (explicitScope decode) = some true) := by
  obtain ⟨_,_,_,rfl⟩ := (submitted_iff ..).mp sent
  obtain ⟨cid,_,scope⟩ := captured_scope decode b agent signal token _ ok
  simp [assistantCell,final_message_inputs,List.getElem?_map,source] at cell
  subst t
  exact ⟨rfl,multiple_matches_visible xs claims dispatch run c effect order published atFocus rows streaming f _
    (cid ▸ first) selected stable decode b.raw rfl scope⟩

section ScalarSnapshot
open SnapshotIsolation

/-- Native edit fields are strings or booleans. Labels encode their JS scalar
    type as well as their value. Property order is the host enumeration order. -/
def fieldEvents (fields : List (String × String)) : List SnapshotIsolation.Event :=
  fields.map fun (k,v) => .atom k v

def lastField (key : String) (fields : List (String × String)) (initial : Option Value) :=
  fields.foldl (fun found (k,v) => if key = k then some (.atom v) else found) initial

private theorem walk_fields (src dst next : Nat) (h : Heap) (fields : List (String × String)) :
    let s : SnapshotIsolation.State := ⟨some (.ref dst),[⟨src,dst⟩],next,h⟩
    ∃ t, walk s (fieldEvents fields ++ [.close]) = some t ∧ t.root = some (.ref dst) ∧
      ∀ k, (t.heap dst).field k = lastField k fields ((h dst).field k) := by
  induction fields generalizing h with
  | nil => exact ⟨_,rfl,rfl,fun _ => rfl⟩
  | cons pair rest ih =>
    obtain ⟨key,label⟩ := pair
    let h' := put h dst ((h dst).write key (.atom label))
    obtain ⟨t,ok,root,reads⟩ := ih h'
    refine ⟨t,ok,root,?_⟩
    intro k
    simpa [lastField,h',put,Row.write] using reads k

/-- For every key of a flat edit argument object, the lossless copy carries
    the observed primitive value. This also proves absence for omitted keys
    and preservation after any list of caller-owned writes. -/
theorem frozen_edit_fields (base src : Nat) (input : Heap) (fields : List (String × String)) :
    let events := SnapshotIsolation.Event.openNode "" src false :: fieldEvents fields ++ [.close]
    ∃ t, walk (start base input) events = some t ∧
      ∀ writes : List (Nat × Row), (∀ w ∈ writes, w.1 < base) → ∀ k,
        follow (change t.heap writes) t.root [k] = lastField k fields none := by
  let h := put input base ⟨Pure.snapKind false,(fun _ => none),[]⟩
  obtain ⟨t,done_,root,fieldsRead⟩ := walk_fields src base (base+1) h fields
  have copied : walk (start base input) (.openNode "" src false :: fieldEvents fields ++ [.close]) = some t := done_
  refine ⟨t,copied,?_⟩
  intro writes old k
  rw [original_writes_preserve_every_path base input _ t copied writes old [k],root]
  simpa [follow,h,put] using fieldsRead k

end ScalarSnapshot

end HarnessSecurity.BatchEditDisplay
