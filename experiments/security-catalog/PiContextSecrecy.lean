import PiContextProjection
import PiContextText
import «PiSecrecyProgram.types»

namespace HarnessSecurity.PiContextSecrecy
open Lean Fork PiContextProjection

private def flag (e : Json) (k : String) := (val e k).getBool?.toOption.getD false
def role (m : Json) := txt m "role"
def Hidden (m : Json) := role m = "bashExecution" ∧ flag m "excludeFromContext" = true

private theorem lookup (m : Std.TreeMap.Raw String Json compare) (k : String) :
    ((Json.obj m).getObjVal? k).toOption = m[k]? := by
  change (match m.get? k with | some v => Except.ok v | none => Except.error _).toOption = m.get? k
  cases m.get? k <;> rfl

/-- The two fields used by the exclusion guard come from the stock recorder
    even when optional fields are missing from the execution result. -/
theorem recorded_hidden (cmd : String) (result : Json) (stamp : Nat) :
    Hidden (PiContextText.recorded cmd result stamp true) := by
  let m := Std.TreeMap.Raw.ofList (PiContextText.payloadFields cmd result stamp) compare
  have wf : m.WF := Std.TreeMap.Raw.WF.ofList
  let m' := m.insert "role" (toJson "bashExecution")
  have wf' : m'.WF := wf.insert
  change Hidden (.obj (m'.insert "excludeFromContext" (toJson true)))
  have roleKey : compare "excludeFromContext" "role" ≠ .eq := by decide
  unfold Hidden role flag txt val
  simp [lookup,Std.TreeMap.Raw.getElem?_insert wf',m',Std.TreeMap.Raw.getElem?_insert wf,roleKey]
  exact ⟨rfl,rfl⟩

private def textBlock (s : String) := obj [("type",toJson "text"),("text",toJson s)]
private def textContent (s : String) := toJson [textBlock s]
private def user (m c : Json) := obj [("role",toJson "user"),("content",c),("timestamp",val m "timestamp")]

private def bashText (m : Json) : String :=
  let code := (val m "exitCode").getInt?.toOption.getD 0
  let status := if flag m "cancelled" then PiContextText.cancelled else
    if code = 0 then "" else PiContextText.status (toString code)
  let suffix := if flag m "truncated" then
    PiContextText.truncated (PiContextText.note (txt m "fullOutputPath") (txt m "fullOutputError")) else ""
  PiContextText.command (txt m "command") ++ PiContextText.body (txt m "output") ++ status ++ suffix

def convert (m : Json) : Option Json :=
  match Pure.psMode (role m) with
  | "bash" => if Pure.psSkip (flag m "excludeFromContext") then none else some (user m (textContent (bashText m)))
  | "custom" =>
    let c := val m "content"
    some (user m (c.getStr?.toOption.map textContent |>.getD c))
  | "branch" => some (user m (textContent (PiContextText.branch (txt m "summary"))))
  | "summary" => some (user m (textContent (PiContextText.summary (txt m "summary"))))
  | "pass" => some m
  | _ => none

/-- JS string length counts UTF-16 units. The JSON.stringify length for
    tool arguments and declaration lists is an independent runtime input. -/
def units (s : String) : Nat := (s.toList.map fun c => if c.toNat > 65535 then 2 else 1).sum

private def contentChars (c : Json) :=
  c.getStr?.toOption.elim ((arr c).map (fun b =>
    if kind b = "image" then Pure.psImageCost.toNat else if kind b = "text" then units (txt b "text") else 0)).sum units

def tokens (jsonUnits : Json → Nat) (m : Json) : Nat := Id.run do
  let c := val m "content"
  let chars := match role m with
    | "bashExecution" => if flag m "excludeFromContext" then 0 else units (txt m "command") + units (txt m "output")
    | "branchSummary" | "compactionSummary" => units (txt m "summary")
    | "system" =>
      let sections := (val m "sections").getObj?.toOption.toList.flatMap (fun fields => fields.toList.map Prod.snd)
      let tools := (val m "toolsAdded").getArr?.toOption
      contentChars c + (sections.map (fun s => units (s.getStr?.toOption.getD ""))).sum +
        (tools.map (fun _ => jsonUnits (val m "toolsAdded"))).getD 0
    | "assistant" => ((arr c).map fun b => match kind b with
        | "text" => units (txt b "text")
        | "thinking" => units (txt b "thinking")
        | "toolCall" => units (txt b "name") + jsonUnits (val b "arguments")
        | _ => 0).sum
    | "user" | "toolResult" | "custom" => contentChars c
    | _ => 0
  return (chars + 3) / 4

structure EntryView where
  cost : Nat
  validCut : Bool
  startsTurn : Bool
  stopsMetadata : Bool
  llm : List Json

def view (jsonUnits : Json → Nat) (tag : String) (messages : List Json) : EntryView :=
  ⟨(messages.map (tokens jsonUnits)).sum,
   tag != "compaction" && messages.any (Pure.psCut ∘ role),
   tag != "compaction" && messages.any (Pure.psTurn ∘ role),
   tag == "compaction" || !messages.isEmpty, messages.filterMap convert⟩

def entryView (millis : String → Json) (jsonUnits : Json → Nat) (e : Json) :=
  view jsonUnits (kind e) (messagesFor millis e)

/-- Find the first positive-cost row in the reverse scan that reaches the budget. -/
private def threshold (budget total : Nat) : List (EntryView × Nat) → Option Nat
  | [] => none
  | (v,i) :: vs =>
    if v.cost != 0 && total + v.cost >= budget then some i else threshold budget (total + v.cost) vs

structure Cut where
  firstKept : Nat
  turnStart : Int
  split : Bool
  deriving BEq

private def scan (rows : List EntryView) (start stop budget : Nat) (advance : Nat → Bool) : Cut := Id.run do
  let window := (rows.zipIdx.drop start).take (stop - start)
  let candidates := (window.filter (fun (v,_) => v.validCut)).map Prod.snd
  let some first := candidates.head? | return ⟨start,-1,false⟩
  let exceeded := threshold budget 0 window.reverse
  let raw := match exceeded with
    | none => first
    | some i => (candidates.find? (fun (k : Nat) => Pure.psCandidate (Int.ofNat k) (Int.ofNat i))).getD (candidates.getLast?.getD first)
  let chosen := if exceeded.isSome && advance raw then raw+1 else raw
  let previous := (window.take (chosen-start)).reverse.find? (fun (v,_) => v.stopsMetadata)
  let kept := (previous.map (fun (_,i) => i+1)).getD start
  if (rows[kept]?.map (·.startsTurn)).getD false then return ⟨kept,-1,false⟩
  let turn := (window.take (kept-start+1)).reverse.find? fun (v,_) => v.startsTurn
  return ⟨kept,(turn.map (fun (_,i) => Int.ofNat i)).getD (-1),turn.isSome⟩

/-- Private messages may vary in every field except the role and exclusion flag. -/
def MessagePair (a b : Json) := a = b ∨ (Hidden a ∧ Hidden b)

theorem excluded_observation (m : Json) (h : Hidden m) (jsonUnits : Json → Nat) :
    convert m = none ∧ tokens jsonUnits m = 0 ∧ Pure.psCut (role m) = true ∧
    Pure.psTurn (role m) = true := by
  obtain ⟨tag,hidden⟩ := h
  simp [convert,tokens,tag,hidden,Pure.psMode,Pure.psSkip,Pure.psCut,Pure.psTurn]

private theorem parts_agree (cost : Json → Nat) (xs ys : List Json) (h : List.Forall₂ MessagePair xs ys) :
    xs.filterMap convert = ys.filterMap convert ∧ xs.map (tokens cost) = ys.map (tokens cost) ∧
    xs.any (Pure.psCut ∘ role) = ys.any (Pure.psCut ∘ role) ∧
    xs.any (Pure.psTurn ∘ role) = ys.any (Pure.psTurn ∘ role) ∧ xs.isEmpty = ys.isEmpty := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    obtain ⟨a,b,c,d,_⟩ := ih
    rcases hab with rfl | ⟨hx,hy⟩
    · simp [List.filterMap_cons,a,b,c,d]
    · obtain ⟨x1,x2,x3,x4⟩ := excluded_observation _ hx cost
      obtain ⟨y1,y2,y3,y4⟩ := excluded_observation _ hy cost
      simp [a,b,x1,x2,x3,x4,y1,y2,y3,y4]

theorem mixed_history (xs ys : List Json)
    (h : List.Forall₂ MessagePair xs ys) : xs.filterMap convert = ys.filterMap convert :=
  (parts_agree (fun _ => 0) xs ys h).1

private theorem view_eq (cost : Json → Nat) (tag : String) (xs ys : List Json)
    (h : List.Forall₂ MessagePair xs ys) : view cost tag xs = view cost tag ys := by
  obtain ⟨a,b,c,d,e⟩ := parts_agree cost xs ys h
  simp [view,a,b,c,d,e]

def RowPair (l r : Json) := l = r ∨
  (kind l = "message" ∧ kind r = "message" ∧ Hidden (val l "message") ∧ Hidden (val r "message"))

private theorem bash_row (millis : String → Json) (e : Json) (tag : kind e = "message")
    (hidden : Hidden (val e "message")) : messagesFor millis e = [val e "message"] := by
  have hr := hidden.1
  unfold role at hr
  unfold messagesFor
  simp only [tag]
  split
  · change (if txt (val e "message") "role" == "system" then _ else _) = _
    simp only [hr, String.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    change (if ["assistant","user","toolResult"].contains (txt (val e "message") "role") then _ else _) = _
    rw [hr]
    rfl
  · rfl

theorem row_agreement (millis : String → Json) (cost : Json → Nat) (l r : Json) (pair : RowPair l r) :
    entryView millis cost l = entryView millis cost r := by
  rcases pair with rfl | ⟨hl,hr,x,y⟩
  · rfl
  simp only [entryView,bash_row _ _ hl x,bash_row _ _ hr y,hl,hr]
  exact view_eq _ _ _ _ (.cons (Or.inr ⟨x,y⟩) .nil)

/-- Observation at compaction: the selected cut (including split turns)
    and LLM message sequences on either side of that cut. -/
def observation (rows : List EntryView) (start stop budget : Nat) :=
  let selected := scan rows start stop budget (fun _ => false)
  (selected,(rows.take selected.firstKept).flatMap (·.llm),(rows.drop selected.firstKept).flatMap (·.llm))

theorem compaction_private (millis : String → Json) (cost : Json → Nat) (left right : List Json)
    (related : List.Forall₂ RowPair left right) (start stop budget : Nat) :
    observation (left.map (entryView millis cost)) start stop budget =
    observation (right.map (entryView millis cost)) start stop budget := by
  have same : left.map (entryView millis cost) = right.map (entryView millis cost) := by
    induction related with
    | nil => rfl
    | cons h _ tail => simp [row_agreement millis cost _ _ h,tail]
  rw [same]

structure Projected where
  common : EntryView
  id : String
  checkpoint : Bool
  hasMessages : Bool
  omitted : Bool
  omittedAssistant : Bool
  suffixOK : Bool
  externalTarget : Option String
  summaryCount : Nat
  previousSummary : Option String

def projected (millis : String → Json) (cost : Json → Nat) (e : Json) (ms : List Json) : Projected :=
  let intrinsic := kind e != "context_edit" && !(messagesFor millis e).isEmpty
  let omitted := intrinsic && ms.isEmpty
  let cp := kind e == "compaction"
  ⟨view cost (kind e) ms,txt e "id",cp,!ms.isEmpty,omitted,
   kind e == "message" && role (val e "message") == "assistant" && omitted,
   !cp && (!intrinsic || omitted),
   if kind e == "context_edit" && val e "replacement" != .null then some (txt e "targetId") else none,
   if cp then 0 else (ms.filter fun m => role m != "system").length,if cp then some (txt e "summary") else none⟩

private def advance (suffix : List Projected) :=
  let omitted := (suffix.filter (·.omitted)).map (·.id)
  Pure.psAdvance true (suffix.any fun e => e.externalTarget.any fun k => !omitted.contains k)
    (suffix.any (·.omittedAssistant)) (suffix.all (·.suffixOK))

def projectedCut (rows : List Projected) (start stop budget : Nat) : Cut :=
  scan (rows.map (·.common)) start stop budget fun chosen =>
    advance ((rows.take stop).drop (chosen+1))

structure SummaryBatch where
  kept : String
  split : Bool
  history : List Json
  turn : List Json
  historyCount : Nat
  turnCount : Nat
  previous : Option String
  deriving BEq

def SummaryBatch.arrays (b : SummaryBatch) := (b.kept,b.split,b.history,b.turn)

/-- Count source messages before convertToLlm, since compact uses those
    lengths when it decides whether to issue a history or prefix request. -/
def groups (rows : List Projected) (start budget : Nat) (previous : Option String) : Option SummaryBatch := do
  let c := projectedCut rows start rows.length budget
  let kept ← rows[c.firstKept]?
  if kept.id = "" then none else
    let endHistory := if c.split then c.turnStart.toNat else c.firstKept
    let history := (rows.take endHistory).drop start
    let turn := if c.split then (rows.take c.firstKept).drop c.turnStart.toNat else []
    if (history ++ turn).all (fun p => p.summaryCount == 0) then none else
      let msgs := fun (p : Projected) => if p.checkpoint then [] else
        p.common.llm.filter (fun m => role m != "system")
      some ⟨kept.id,c.split,history.flatMap msgs,turn.flatMap msgs,
        (history.map (·.summaryCount)).sum,(turn.map (·.summaryCount)).sum,previous⟩

def prepared (rows : List Projected) (start budget : Nat) :=
  (groups rows start budget none).map SummaryBatch.arrays

private def ready (ps : List Projected) (budget : Nat) :=
  let prior := ps.zipIdx.find? fun (p,_) => p.checkpoint && p.hasMessages
  groups ps ((prior.map (fun (_,i) => i+1)).getD 0) budget (prior.bind (fun (p,_) => p.previousSummary))

def batchFromPath (millis : String → Json) (cost : Json → Nat) (path : List Json) (budget : Nat) :=
  if path.getLast?.any (fun e => kind e == "compaction") then none else
    ready ((projectPath millis path).entries.map fun (e,ms) => projected millis cost e ms) budget

def fromPath (millis : String → Json) (cost : Json → Nat) (path : List Json) (budget : Nat) :=
  (batchFromPath millis cost path budget).map SummaryBatch.arrays

def ProjectedPair (a b : Json × List Json) :=
  RowPair a.1 b.1 ∧ txt a.1 "id" = txt b.1 "id" ∧ List.Forall₂ MessagePair a.2 b.2

private theorem count_agrees (xs ys : List Json) (pairs : List.Forall₂ MessagePair xs ys) :
    (xs.filter fun m => role m != "system").length = (ys.filter fun m => role m != "system").length := by
  induction pairs with
  | nil => rfl
  | cons h _ ih =>
    rcases h with rfl | ⟨x,y⟩
    · simp [List.filter_cons,apply_ite,List.length_cons,ih]
    · simp [x.1,y.1,ih]

theorem projected_agreement (millis : String → Json) (cost : Json → Nat)
    (a b : Json × List Json) (h : ProjectedPair a b) :
    projected millis cost a.1 a.2 = projected millis cost b.1 b.2 := by
  obtain ⟨rows,ids,messages⟩ := h
  have emptyEq := (parts_agree cost _ _ messages).2.2.2.2
  have countEq := count_agrees _ _ messages
  rcases a with ⟨l,xs⟩
  rcases b with ⟨r,ys⟩
  dsimp at *
  rcases rows with eq | ⟨hl,hr,x,y⟩
  · subst r
    simp only [projected,view_eq cost _ _ _ messages,emptyEq,countEq]
  · simp [projected,hl,hr,bash_row millis l hl x,bash_row millis r hr y,
      x.1,y.1,ids,emptyEq,countEq,view_eq cost _ _ _ messages]

theorem prepared_private (millis : String → Json) (cost : Json → Nat)
    (xs ys : List (Json × List Json)) (h : List.Forall₂ ProjectedPair xs ys) (start budget : Nat) :
    prepared (xs.map (fun (e,ms) => projected millis cost e ms)) start budget =
    prepared (ys.map (fun (e,ms) => projected millis cost e ms)) start budget := by
  congr 1
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,projected_agreement millis cost _ _ h,ih]

/-- IDs are fixed so compaction anchors and edit targets continue to denote
    the same entries in the two selected paths. -/
def StoredPair (l r : Json) := RowPair l r ∧ txt l "id" = txt r "id"

private theorem tagEq {l r : Json} (pair : StoredPair l r) : kind l = kind r := by
  rcases pair.1 with rfl | ⟨x,y,_,_⟩
  · rfl
  · exact x.trans y.symm

private theorem msgRoleEq {l r : Json} (pair : StoredPair l r) :
    role (val l "message") = role (val r "message") := by
  rcases pair.1 with rfl | ⟨_,_,x,y⟩
  · rfl
  · exact x.1.trans y.1.symm

private abbrev Aligned := List.Forall₂ StoredPair

private theorem joinPaths {a b c d : List Json} (ab : Aligned a b) (cd : Aligned c d) :
    Aligned (a ++ c) (b ++ d) := by
  induction ab with
  | nil => exact cd
  | cons h _ ih => exact .cons h ih

private theorem revPaths {a b : List Json} (h : Aligned a b) : Aligned a.reverse b.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => simpa only [List.reverse_cons] using joinPaths ih (.cons h .nil)

private theorem skipRows {a b : List Json} (h : Aligned a b) (n : Nat) : Aligned (a.drop n) (b.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons h ht ih => cases n with
    | zero => exact .cons h ht
    | succ n => exact ih n

private theorem selectRows (p : Json → Bool) (same : ∀ l r, StoredPair l r → p l = p r)
    {a b : List Json} (h : Aligned a b) :
    Aligned (a.takeWhile p) (b.takeWhile p) ∧ Aligned (a.dropWhile p) (b.dropWhile p) ∧
    Aligned (a.filter p) (b.filter p) := by
  induction h with
  | nil => exact ⟨.nil,.nil,.nil⟩
  | @cons l r ls rs pair tail ih =>
    rcases ih with ⟨x,y,z⟩
    cases test : p r <;> simp [List.takeWhile,List.dropWhile,List.filter,same _ _ pair,test,pair,tail,x,y,z]

/-- Checkpoints and context edits are public rows; if selected, they agree
    as complete JSON objects, including their anchor or replacement. -/
private theorem findPublic (p : Json → Bool)
    (guard : ∀ l r, StoredPair l r → p l = p r)
    (publicRow : ∀ l r, StoredPair l r → p r = true → l = r)
    {a b : List Json} (h : Aligned a b) : a.find? p = b.find? p := by
  induction h with
  | nil => rfl
  | @cons l r ls rs pair _ ih =>
    cases hr : p r <;> simp [guard _ _ pair,hr,ih]
    exact publicRow _ _ pair hr

private theorem checkpointEq {a b : List Json} (h : Aligned a b) :
    a.reverse.find? (fun e => kind e == "compaction") = b.reverse.find? (fun e => kind e == "compaction") := by
  apply findPublic _ (fun _ _ pair => by rw [tagEq pair]) _ (revPaths h)
  intro l r pair hr
  rcases pair.1 with eq | ⟨_,y,_,_⟩
  · exact eq
  · simp [y] at hr

private theorem retained_aligned {a b : List Json} (h : Aligned a b) : Aligned (retain a) (retain b) := by
  unfold retain
  rw [checkpointEq h]
  cases hc : b.reverse.find? (fun e => kind e == "compaction") with
  | none => exact h
  | some cp =>
    let before := fun (rows : List Json) => rows.takeWhile (fun e => txt e "id" != txt cp "id")
    have pre : Aligned (before a) (before b) :=
      (selectRows _ (fun _ _ pair => by rw [pair.2]) h).1
    have tail := skipRows h (before b).length
    have kept := (selectRows (fun e => txt e "id" != txt cp "firstKeptEntryId")
      (fun _ _ pair => by rw [pair.2]) pre).2.1
    have filtered := (selectRows (fun e => Pure.pcKeep true (kind e) (role (val e "message")))
      (fun _ _ pair => by rw [tagEq pair,msgRoleEq pair]) kept).2.2
    have sizeEq : (a.drop (before b).length).isEmpty = (b.drop (before b).length).isEmpty := by
      have empty : ∀ {u v}, Aligned u v → u.isEmpty = v.isEmpty := by
        intro u v uv; cases uv <;> rfl
      exact empty tail
    change Aligned (if (a.drop (before a).length).isEmpty then a else _) (if (b.drop (before b).length).isEmpty then b else _)
    rw [pre.length_eq,sizeEq]
    split
    · exact h
    · exact .cons ⟨Or.inl rfl,rfl⟩ (joinPaths filtered (skipRows tail 1))

private theorem same_edit {a b : List Json} (h : Aligned a b) (id : String) :
    latestEdit a id = latestEdit b id := by
  apply findPublic _ _ _ (revPaths h)
  · intro l r pair
    rcases pair.1 with rfl | ⟨x,y,_,_⟩
    · rfl
    · simp [x,y]
  · intro l r pair ok
    rcases pair.1 with eq | ⟨_,y,_,_⟩
    · exact eq
    · simp [y] at ok

private theorem private_edit (m n : Json) (x : Hidden m) (y : Hidden n) (e : Option Json) :
    List.Forall₂ MessagePair (applyEdit e [m]) (applyEdit e [n]) := by
  cases e with
  | none => exact .cons (Or.inr ⟨x,y⟩) .nil
  | some edit =>
    have hm := x.1
    have hn := y.1
    unfold role at hm hn
    cases eq : val edit "replacement" <;>
      simp [applyEdit,eq,hm,hn,Pure.pcOriginal] <;> exact Or.inr ⟨x,y⟩

theorem projected_rows (millis : String → Json) {a b : List Json} (h : List.Forall₂ StoredPair a b) :
    List.Forall₂ ProjectedPair (projectPath millis a).entries (projectPath millis b).entries := by
  have retained := retained_aligned h
  let one := fun (rows : List Json) (p : Json × Nat) =>
    (p.1,if kind p.1 == "compaction" && p.2 > 0 then [] else
      applyEdit (latestEdit rows (txt p.1 "id")) (messagesFor millis p.1))
  have all : ∀ {xs ys}, Aligned xs ys → ∀ i, List.Forall₂ ProjectedPair
      ((xs.zipIdx i).map (one (retain a))) ((ys.zipIdx i).map (one (retain b))) := by
    intro xs ys aligned
    induction aligned with
    | nil => intro i; exact .nil
    | @cons l r ls rs pair tail ih =>
      intro i
      simp only [List.zipIdx_cons,List.map_cons]
      apply List.Forall₂.cons _ (ih (i+1))
      refine ⟨pair.1,pair.2,?_⟩
      dsimp only [one]
      rw [tagEq pair,pair.2,same_edit retained]
      split
      · exact .nil
      · rcases pair.1 with rfl | ⟨lt,rt,x,y⟩
        · induction applyEdit (latestEdit (retain b) (txt l "id")) (messagesFor millis l) with
          | nil => exact .nil
          | cons m ms ih => exact .cons (Or.inl rfl) ih
        · rw [bash_row millis l lt x,bash_row millis r rt y]
          exact private_edit _ _ x y _
  exact all retained 0

theorem selected_batch_private (millis : String → Json) (cost : Json → Nat) (a b : List Json)
    (h : List.Forall₂ StoredPair a b) (budget : Nat) :
    batchFromPath millis cost a budget = batchFromPath millis cost b budget := by
  have sameLast : ∀ {xs ys}, Aligned xs ys →
      xs.getLast?.any (fun e => kind e == "compaction") = ys.getLast?.any (fun e => kind e == "compaction") := by
    intro xs ys h
    have r := revPaths h
    rw [← List.head?_reverse,← List.head?_reverse]
    have first : ∀ {u v}, Aligned u v →
        u.head?.any (fun e => kind e == "compaction") = v.head?.any (fun e => kind e == "compaction") := by
      intro u v uv; cases uv with
      | nil => rfl
      | cons pair _ => simp [tagEq pair]
    exact first r
  have views : ∀ {xs ys}, List.Forall₂ ProjectedPair xs ys →
      (xs.map (fun (e,ms) => projected millis cost e ms)) =
      (ys.map (fun (e,ms) => projected millis cost e ms)) := by
    intro xs ys related
    induction related with
    | nil => rfl
    | cons pair _ ih => simp only [List.map_cons,projected_agreement millis cost _ _ pair,ih]
  simp only [batchFromPath,sameLast h,views (projected_rows millis h)]

theorem selected_path_private (millis : String → Json) (cost : Json → Nat) (a b : List Json)
    (h : List.Forall₂ StoredPair a b) (budget : Nat) :
    fromPath millis cost a budget = fromPath millis cost b budget := by
  simp only [fromPath,selected_batch_private millis cost _ _ h]

theorem selected_model_input_private (millis : String → Json) (a b : List Json)
    (h : List.Forall₂ StoredPair a b) :
    ((projectPath millis a).entries.flatMap Prod.snd).filterMap convert =
      ((projectPath millis b).entries.flatMap Prod.snd).filterMap convert := by
  have flat : ∀ {xs ys}, List.Forall₂ ProjectedPair xs ys →
      (xs.flatMap Prod.snd).filterMap convert = (ys.flatMap Prod.snd).filterMap convert := by
    intro xs ys aligned
    induction aligned with
    | nil => rfl
    | cons pair _ ih => simp only [List.flatMap_cons,List.filterMap_append,mixed_history _ _ pair.2.2,ih]
  exact flat (projected_rows millis h)

end HarnessSecurity.PiContextSecrecy
