import Fork
import «ToolRecordProgram.types»

namespace HarnessSecurity.ToolRecord
open Lean Fork

def own (j : Json) (k : String) := (j.getObjVal? k).isOk
def nonempty (j : Json) (k : String) := txt j k != ""
def message (e : Json) := if kind e == "user/message" then data e else val (data e) "message"
def blocks (e : Json) := arr (val (message e) "content")
def addition (b : Json) := kind b == "tool-addition"
def removal (b : Json) := kind b == "tool-removal"
def additions (e : Json) := (blocks e).filter addition

/-- Current message shape for data records materialized from JSON. -/
def messageOK (e : Json) : Bool :=
  let tag := kind e
  let role := Pure.trRole tag
  if role == "" then true else
    let m := message e
    let src := val m "source"
    nonempty m "id" && !Pure.trWrongRole (txt m "role") role && nonempty src "kind" && (val m "content").getArr?.isOk &&
      (tag != "system/message" || !Pure.trWrongSystem (txt src "kind")) &&
      (tag != "assistant/message" || !Pure.trWrongModel (txt src "kind") (nonempty src "provider" && nonempty src "model")) &&
      (tag != "tool/result" || (!Pure.trWrongTool (txt src "kind") (val src "callId").getStr?.isOk (txt src "callId") &&
        txt m "toolCallId" == txt src "callId" && (!own (data e) "error" || (val m "isError").getBool?.toOption == some true)))

def localBlock (developer : Bool) (b : Json) : Bool :=
  if addition b || removal b then developer && nonempty b "toolName" &&
    (!addition b || !Pure.trInline (own b "tool"))
  else true

/-- Selection preserves duplicate definitions so ambiguity cannot be discarded by lookup. -/
def matching (header b : Json) := (arr (val (val (data header) "header") "tools")).filter
  fun d => val d "name" == val b "toolName"

def selectedDefinition (header b : Json) := (arr (val (val (data header) "header") "tools")).find?
  fun d => val d "name" == val b "toolName"

private theorem find_head (p : α → Bool) (xs : List α) : xs.find? p = (xs.filter p).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases test : p x
    · simpa only [List.find?_cons,List.filter_cons,test,Bool.false_eq_true,ite_false] using ih
    · simp only [List.find?_cons,List.filter_cons,test,ite_true,List.head?_cons]

theorem selected_unique (h b d : Json) (onlyMatch : matching h b = [d]) :
    selectedDefinition h b = some d := by
  unfold selectedDefinition
  rw [find_head]
  change (matching h b).head? = some d
  rw [onlyMatch]
  rfl

def completeDefinition (d : Json) : Bool :=
  !Pure.trIncomplete (val d "description").getStr?.isOk (val d "parameters").getObj?.isOk &&
    !Pure.trBadDefer (own d "deferLoading") ((val d "deferLoading").getBool?.toOption == some true)

def resolves (h b : Json) : Bool :=
  let defs := matching h b
  !Pure.trBadCount defs.length && defs.head?.any completeDefinition

theorem resolves_iff (h b : Json) : resolves h b = true ↔
    ∃ d, matching h b = [d] ∧ (val d "description").getStr?.isOk = true ∧
      (val d "parameters").getObj?.isOk = true ∧
      (own d "deferLoading" = true → (val d "deferLoading").getBool?.toOption = some true) := by
  unfold resolves
  cases hs : matching h b with
  | nil => simp [Pure.trBadCount]
  | cons d ds =>
    cases ds <;>
      simp [Pure.trBadCount,completeDefinition,Pure.trIncomplete,Pure.trBadDefer] <;> grind

def headerRef (e : Json) := (val (data e) "headerSeq").getNat?.toOption

/-- Null elements would throw when the stock Array.filter callback reads tool.name. -/
def bound (history : List Json) (pos : Nat) (negZero : Bool) (e : Json) : Bool :=
  ((headerRef e).any fun (ref : Nat) =>
    Pure.trIndex true (decide (ref ≤ 9007199254740991)) true negZero &&
    (history[ref]?.any fun h =>
      !Pure.trBadRef ref pos (kind h) &&
      !((arr (val (val (data h) "header") "tools")).contains Json.null) &&
      (additions e).all (resolves h)))

def checked (history : List Json) (pos : Nat) (negZero : Bool) (e : Json) : Bool :=
  messageOK e && (Pure.trRole (kind e) == "" ||
    ((blocks e).all (localBlock (kind e == "developer/message")) &&
     (kind e != "developer/message" ||
       (if (additions e).isEmpty then !own (data e) "headerSeq"
        else !(blocks e).contains Json.null && bound history pos negZero e))))

/-- Negative-zero positions retain the sign lost when JS Numbers enter Lean.Json. -/
def accepted (history : List Json) (negativeZeros : List Nat) :=
  (List.range history.length).all fun i => history[i]?.any (checked history i (negativeZeros.contains i))

theorem checked_at (history : List Json) (zeros : List Nat) (i : Nat) (e : Json)
    (ok : accepted history zeros = true) (atPos : history[i]? = some e) :
    checked history i (zeros.contains i) e = true := by
  have lt : i < history.length := by
    by_contra! bad
    simp [List.getElem?_eq_none (by omega : history.length ≤ i)] at atPos
  have := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  simpa [atPos] using this

theorem historical_definition (history : List Json) (pos : Nat) (nz : Bool) (e b : Json)
    (ok : checked history pos nz e = true) (dev : kind e = "developer/message")
    (member : b ∈ additions e) :
    ∃ ref h d, headerRef e = some ref ∧ ref < pos ∧ nz = false ∧
      history[ref]? = some h ∧ kind h = "request/header" ∧ matching h b = [d] ∧
      (val d "description").getStr?.isOk = true ∧ (val d "parameters").getObj?.isOk = true ∧
      (own d "deferLoading" = true → (val d "deferLoading").getBool?.toOption = some true) := by
  have ne : (additions e).isEmpty = false := by
    cases h : additions e <;> simp_all
  simp [checked,dev,Pure.trRole,ne] at ok
  have bh := ok.2.2.2
  unfold bound at bh
  cases hr : headerRef e with
  | none => simp [hr] at bh
  | some ref =>
    cases hh : history[ref]? with
    | none => simp [hr,hh] at bh
    | some h =>
      simp [hr,hh,Pure.trBadRef,Pure.trIndex] at bh
      obtain ⟨d,unique,props⟩ := (resolves_iff h b).mp (by grind)
      exact ⟨ref,h,d,rfl,by grind,by grind,hh,by grind,unique,props⟩

theorem change_requires_developer (history : List Json) (pos : Nat) (nz : Bool) (e b : Json)
    (ok : checked history pos nz e = true) (surface : Pure.trRole (kind e) ≠ "")
    (member : b ∈ blocks e) (change : addition b = true ∨ removal b = true) :
    kind e = "developer/message" ∧ nonempty b "toolName" = true ∧
      (addition b = true → own b "tool" = false) := by
  simp [checked,surface] at ok
  have block := ok.2.1 b member
  rcases change with add | rem <;> simp_all [localBlock,Pure.trInline]
  grind

/-- The source and payload of a restored tool result identify the same call. -/
theorem result_provenance (history : List Json) (pos : Nat) (nz : Bool) (e : Json)
    (ok : checked history pos nz e = true) (result : kind e = "tool/result") :
    let m := message e
    let src := val m "source"
    txt m "role" = "tool" ∧ txt src "kind" = "tool" ∧ txt src "callId" ≠ "" ∧
      txt m "toolCallId" = txt src "callId" ∧
      (own (data e) "error" = true → (val m "isError").getBool?.toOption = some true) := by
  have shape := (Bool.and_eq_true_iff.mp ok).1
  simp [messageOK,result,Pure.trRole,Pure.trWrongRole,Pure.trWrongTool] at shape
  dsimp only
  grind

end HarnessSecurity.ToolRecord
