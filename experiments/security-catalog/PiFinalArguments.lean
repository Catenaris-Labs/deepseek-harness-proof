import PiInvocation
import PiStreamFailure
import JsText
import «PiFinalArgumentsProgram.types»

namespace HarnessSecurity.PiFinalArguments
open Pure
abbrev Units := List Nat
abbrev units := SpillStorage.jsUnits

/-- Resolved events of one JSON function-call slot. A per-item close can
    omit its argument text; an explicit arguments.done can supply empty text. -/
inductive Piece
  | delta (text : Units)
  | replace (text : Units)

def accumulate (prior : Units) : List Piece → Units
  | [] => prior
  | .delta d :: es => accumulate (prior ++ d) es
  | .replace r :: es => accumulate r es

def closeText (initial : Units) (pieces : List Piece) (itemText : Units) : Units :=
  if itemText.isEmpty then accumulate initial pieces else itemText

/-- The preview includes the incremental parser and its cached snapshot.
    The final-argument property holds for any implementations of these
    callbacks whenever they return normally. -/
structure PreviewOps (α : Type) where
  fresh : α
  append : α → Units → α
  snapshot : α → α

structure Buffer (α : Type) where
  text : Units
  preview : α

def appendPiece (ops : PreviewOps α) (b : Buffer α) (d : Units) : Buffer α :=
  ⟨b.text ++ d,ops.append b.preview d⟩

def update (ops : PreviewOps α) (b : Buffer α) : Piece → Buffer α
  | .delta d => appendPiece ops b d
  | .replace r =>
    if b.text <+: r then
      let d := r.drop b.text.length
      if d.isEmpty then ⟨b.text,ops.snapshot b.preview⟩ else appendPiece ops b d
    else appendPiece ops ⟨[],ops.fresh⟩ r

theorem replace_text (ops : PreviewOps α) (b : Buffer α) (r : Units) :
    (update ops b (.replace r)).text = r := by
  cases b with
  | mk s p =>
    by_cases h : s <+: r
    · obtain ⟨tail,rfl⟩ := h
      cases tail <;> simp [update,appendPiece]
    · simp [update,appendPiece,h]

theorem erase_preview (ops : PreviewOps α) (b : Buffer α) (events : List Piece) :
    (events.foldl (update ops) b).text = accumulate b.text events := by
  induction events generalizing b with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | delta d => exact ih (appendPiece ops b d)
    | replace r => simpa [accumulate,replace_text] using ih (update ops b (.replace r))

def nativeClose (ops : PreviewOps α) (b : Buffer α) (events : List Piece) (last : Units) :=
  let acc := events.foldl (update ops) b
  if last.isEmpty then acc.text else (update ops acc (.replace last)).text

theorem native_close_eq (ops : PreviewOps α) (b : Buffer α) (events : List Piece) (last : Units) :
    nativeClose ops b events last = closeText b.text events last := by
  simp [nativeClose,closeText,erase_preview,replace_text]

/-- Projected response events. has/done flags and tags are taken from the
    SDK event delivered to processResponsesStream, before lookup by output index. -/
inductive Frame
  | added (index : Nat) (item : PiStreamFailure.Item) (initial : Units)
  | argument (index : Nat) (piece : Piece)
  | done (index : Nat) (item : PiStreamFailure.Item) (itemText : Units)

def Frame.index : Frame → Nat
  | .added i .. | .argument i .. | .done i .. => i

structure Slot where
  item : PiStreamFailure.Item
  initial : Units
  reversed : List Piece := []

structure Finished where
  call : PiStreamFailure.OpenCall
  text : Units

def fresh (item : PiStreamFailure.Item) (raw : Units) : Option Slot :=
  if item.tag = 0 then none else some ⟨item,raw,[]⟩

def slotStep (slot : Option Slot) : Frame → Option Slot × Option Finished
  | .added _ item raw => ((fresh item raw).orElse (fun _ => slot),none)
  | .argument _ piece =>
    match slot with
    | some s@⟨.json _,_,_⟩ => (some {s with reversed := piece :: s.reversed},none)
    | _ => (slot,none)
  | .done _ item raw =>
    let current := slot.orElse (fun _ => fresh item raw)
    match current with
    | none => (none,none)
    | some s =>
      if s.item.tag ≠ item.tag then (current,none) else
        match s.item with
        | .json call => (none,some ⟨call,closeText s.initial s.reversed.reverse raw⟩)
        | _ => (none,none)

def completions (index : Nat) (slot : Option Slot) : List Frame → List Finished
  | [] => []
  | e::es =>
    if e.index = index then
      let (next,result) := slotStep slot e
      result.toList ++ completions index next es
    else completions index slot es

theorem other_indices_irrelevant (index : Nat) (slot : Option Slot) (events : List Frame) :
    completions index slot events = completions index slot (events.filter (fun e => e.index == index)) := by
  induction events generalizing slot with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.index = index <;> simp [completions,h,ih]

theorem close_uses_opening (i : Nat) (opened ended : PiStreamFailure.OpenCall)
    (initial last : Units) (history : List Piece) :
    slotStep (some ⟨.json opened,initial,history.reverse⟩) (.done i (.json ended) last) =
      (none,some ⟨opened,closeText initial history last⟩) := by
  simp [slotStep,PiStreamFailure.Item.tag]

theorem replacement_forgets_prefix (a b : Units) (xs ys suffix : List Piece) (r : Units) :
    accumulate a (xs ++ [.replace r] ++ suffix) = accumulate b (ys ++ [.replace r] ++ suffix) := by
  have cut (x : Units) (es : List Piece) :
      accumulate x (es ++ [.replace r] ++ suffix) = accumulate r suffix := by
    induction es generalizing x with
    | nil => rfl
    | cons e es ih => cases e <;> exact ih _
  rw [cut,cut]

theorem split_delta (prior a b : Units) (tail : List Piece) :
    accumulate prior (.delta a :: .delta b :: tail) = accumulate prior (.delta (a ++ b) :: tail) := by
  simp [accumulate,List.append_assoc]

private def hex (n : Nat) := if n < 10 then 48+n else 87+n
private def hexDigit (n : Nat) : Bool :=
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)

def control (n : Nat) : Units :=
  let short := piArgShortEscape n
  if short.isEmpty then [92,117,48,48,hex (n/16),hex (n%16)] else units short

/-- Scan JS code units. A recognized escape copies its remaining units
    literally; an invalid escape doubles the slash and reprocesses its tail. -/
def repairFrom (inside : Bool) (skip : Nat) : Units → Units
  | [] => []
  | c::cs =>
    if skip > 0 then c :: repairFrom inside (skip-1) cs
    else
      let digits := (cs.drop 1).take 4
      let unicode := cs.head? == some 117 && digits.length == 4 && digits.all hexDigit
      match piArgRepairStep inside c unicode (cs.head?.any (fun n => piArgSimpleEscape n)) (c < 32) with
      | 0 => c :: repairFrom (c == 34) 0 cs
      | 1 => c :: repairFrom false 0 cs
      | 2 => c :: repairFrom true 5 cs
      | 3 => c :: repairFrom true 1 cs
      | 4 => [92,92] ++ repairFrom true 0 cs
      | 5 => control c ++ repairFrom true 0 cs
      | _ => c :: repairFrom true 0 cs

def repair := repairFrom false 0

/-- The only native primitive is JSON.parse. Successful objects carry their
    value identity. A non-object result and a thrown diagnostic are distinct. -/
inductive Parsed where
  | object (value : Nat)
  | other
  | thrown (error : Units)
  deriving DecidableEq

def readJSON (parse : Units → Parsed) (raw : Units) : Parsed :=
  match parse raw with
  | .thrown e => if repair raw == raw then .thrown e else parse (repair raw)
  | ok => ok

inductive FinalArgs
  | ok (value : Nat)
  | bad (diagnostic : Units)
  deriving DecidableEq

def finish (parse : Units → Parsed) (empty : Nat) (raw : Units) : FinalArgs :=
  let bad (e : Units) := FinalArgs.bad (e ++ units piArgSeparator ++ raw)
  if raw.all JsText.whitespaceCode then .ok empty else
  match readJSON parse raw with
  | .object v => .ok v
  | .other => bad (units piArgNonObject)
  | .thrown e => bad e

theorem first_parse_wins (parse : Units → Parsed) (empty v : Nat) (raw : Units)
    (present : raw.all JsText.whitespaceCode = false) (accept : parse raw = .object v) :
    finish parse empty raw = .ok v := by simp [finish,present,readJSON,accept]

theorem bad_preserves_received (parse : Units → Parsed) (empty : Nat) (raw diagnostic : Units)
    (bad : finish parse empty raw = .bad diagnostic) : raw <:+ diagnostic := by
  unfold finish at bad
  split at bad
  · contradiction
  · split at bad <;> simp_all [List.IsSuffix] <;> rw [← List.append_assoc] at bad <;> exact ⟨_,bad⟩

theorem diagnostic_present (parse : Units → Parsed) (empty : Nat) (raw d : Units)
    (bad : finish parse empty raw = .bad d) : d.isEmpty = false := by
  have sep : (units piArgSeparator).isEmpty = false := by decide
  unfold finish at bad
  split at bad
  · contradiction
  · split at bad <;> simp_all <;> subst d <;> simp_all

/-- prepareArguments runs before validation and can replace the arguments
    object. The source's spread preserves the diagnostic on the call. -/
def invoke (route : PermissionEntry.PiRoute) (tools : List PiInvocation.Tool) (name id : String)
    (g : PiInvocation.Gates) (codec : PiInvocation.Codec) (ctx : Bool) (empty : Nat) (args : FinalArgs) :=
  let (v,err) := match args with
    | .ok value => (value,[])
    | .bad diagnostic => (empty,diagnostic)
  let check (tool : PiInvocation.Tool) (input : Nat) := if err.isEmpty then codec.validate tool input else none
  let guarded : PiInvocation.Codec := {codec with validate := check}
  PiInvocation.enter route tools ⟨name,v,id⟩ g guarded ctx

theorem final_entry_iff (route : PermissionEntry.PiRoute) (ts : List PiInvocation.Tool)
    (name id : String) (g : PiInvocation.Gates) (codec : PiInvocation.Codec) (ctx : Bool)
    (parse : Units → Parsed) (empty : Nat) (initial : Units) (events : List Piece) (last : Units)
    (entry : PiInvocation.Entry) :
    invoke route ts name id g codec ctx empty (finish parse empty (closeText initial events last)) = some entry ↔
      ∃ v, finish parse empty (closeText initial events last) = .ok v ∧
        PiInvocation.enter route ts ⟨name,v,id⟩ g codec ctx = some entry := by
  cases h : finish parse empty (closeText initial events last) with
  | ok v => simp [invoke]
  | bad d =>
    have nonempty := diagnostic_present _ _ _ _ h
    simp [invoke,PiInvocation.enter_iff,nonempty]

theorem nonempty_item_controls_entry (route : PermissionEntry.PiRoute) (ts : List PiInvocation.Tool)
    (name id : String) (g : PiInvocation.Gates) (codec : PiInvocation.Codec) (ctx : Bool)
    (parse : Units → Parsed) (empty : Nat) (a b : Units) (xs ys : List Piece) (last : Units)
    (supplied : last.isEmpty = false) :
    invoke route ts name id g codec ctx empty (finish parse empty (closeText a xs last)) =
      invoke route ts name id g codec ctx empty (finish parse empty (closeText b ys last)) := by
  simp [closeText,supplied]

/-- A final tool entry uses the prepared and schema-validated value from
    the complete wire text. The source preview's type and implementation
    do not appear among the admission conditions. -/
theorem streamed_entry (ops : PreviewOps α) (buffer : Buffer α) (events : List Piece) (last : Units)
    (route : PermissionEntry.PiRoute) (ts : List PiInvocation.Tool) (name id : String)
    (g : PiInvocation.Gates) (codec : PiInvocation.Codec) (ctx : Bool) (parse : Units → Parsed)
    (empty : Nat) (e : PiInvocation.Entry) :
    invoke route ts name id g codec ctx empty (finish parse empty (nativeClose ops buffer events last)) = some e ↔
      ∃ v, finish parse empty (closeText buffer.text events last) = .ok v ∧
        PiInvocation.selection ts ⟨name,v,id⟩ = some e.tool ∧
        (∃ prepared, codec.prepare e.tool v = some prepared ∧ codec.validate e.tool prepared = some e.args) ∧
        e.id = id ∧ g.aborted = false ∧
        (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧
        PiInvocation.canStart route g.jobAbort = true ∧ ctx = true := by
  simp only [native_close_eq,final_entry_iff,PiInvocation.enter_iff]

def Frame.itemEvent : Frame → Option PiStreamFailure.ItemEvent
  | .added i t _ => some (.added i t)
  | .done i t _ => some (.done i t)
  | .argument .. => none

/-- A projected tool entry for one completed JSON call. The selected
    occurrence in the per-index completion list is not its public call ID. -/
def batchArgument (s : PiSessionAudit.State) (token index occurrence : Nat) (frames : List Frame)
    (returned saw signal parallel : Bool) (ts : List PiInvocation.Tool) (g : PiInvocation.Gates)
    (codec : PiInvocation.Codec) (ctx : Bool) (parse : Units → Parsed) (empty : Nat) := do
  let c ← (completions index none frames)[occurrence]?
  let _ ← PiStreamFailure.finalGate s token returned saw "toolUse" "" (frames.filterMap Frame.itemEvent) signal true
  invoke (if parallel then .parallel else .serial) ts c.call.name c.call.id g codec ctx empty
    (finish parse empty c.text)

theorem batch_entry_requires_closed_calls (s : PiSessionAudit.State) (token index n : Nat) (frames : List Frame)
    (returned saw signal parallel : Bool) (ts : List PiInvocation.Tool) (g : PiInvocation.Gates)
    (codec : PiInvocation.Codec) (ctx : Bool) (parse : Units → Parsed) (empty : Nat) (e : PiInvocation.Entry)
    (entered : batchArgument s token index n frames returned saw signal parallel ts g codec ctx parse empty = some e) :
    saw = true ∧ signal = false ∧ returned = true ∧
      PiStreamFailure.unmatched (PiStreamFailure.trace (fun _ => none) 0 (frames.filterMap Frame.itemEvent)) = [] := by
  unfold batchArgument at entered
  cases h : (completions index none frames)[n]? <;> simp [h] at entered
  cases pass : PiStreamFailure.finalGate s token returned saw "toolUse" "" (frames.filterMap Frame.itemEvent) signal true
  · simp [pass] at entered
  · have checked := (PiStreamFailure.tool_use_batch_exact s token (frames.filterMap Frame.itemEvent)
        returned saw signal true "").mp (by simp [pass])
    exact ⟨checked.1,checked.2.1,checked.2.2.1,checked.2.2.2.2⟩

end HarnessSecurity.PiFinalArguments
