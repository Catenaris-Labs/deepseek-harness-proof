import ApprovedWrite
import FileMutation
import JsText
import «ApprovedEditProgram.types»

namespace HarnessSecurity.ApprovedEdit
open FileMutation FileWrite ApprovalLifetime

/-- Schema-validated strings before parseEditArgs checks value constraints. -/
structure Args where
  path : String
  oldText : String
  newText : String
  all : Option Bool
  desired : Option String := none
  why : Option String := none

structure Run where
  preset : String
  actor : String → Option Nat
  input : ToolInputs
  base : Escalation.Policy
  decision : Escalation.Decision
  log : List Escalation.Event
  host : Host
  view : View
  replies : ApprovedWrite.Replies

abbrev Claim := ApprovalEffects.Claim Args

def literalEdit (a : Args) : Edit := ⟨a.oldText,a.newText,a.all.getD false⟩

def request (c : Claim) (r : Run) : EditRequest :=
  let cap := c.2.capture
  let a := cap.args
  ⟨r.actor cap.agent,cap.callId,a.path,literalEdit a,
    ⟨a.desired,a.why,(JsText.trim (a.why.getD "")).isEmpty⟩⟩

def admissible (c : Claim) :=
  let a := c.2.capture.args
  c.2.capture.tool == "edit" && Pure.aeValid (JsText.trim a.path).isEmpty a.oldText a.newText

theorem admissible_iff (c : Claim) :
    admissible c = true ↔ c.2.capture.tool = "edit" ∧ JsText.trim c.2.capture.args.path ≠ "" ∧
      c.2.capture.args.oldText ≠ "" ∧ c.2.capture.args.oldText ≠ c.2.capture.args.newText := by
  simp [admissible,Pure.aeValid,String.isEmpty_iff]

/-- All fields of the tool-supplied call card, in source order. The optional
    oldText is null on an empty input and the locations list has one path. -/
def preview (a : Args) :=
  ("diff","Edit " ++ a.path,[(a.path,if a.oldText.isEmpty then none else some a.oldText,a.newText)],[a.path])

theorem same_display_different_scope (cap : ApprovalBinding.Capture Args) (reasons : ApprovalBinding.Reasons)
    (original : String) (nonempty : (normalize cap.args.oldText).isEmpty = false)
    (many : 1 < (original.splitOn (normalize cap.args.oldText)).length - 1) :
    let off := {cap with args := {cap.args with all := some false}}
    let on := {cap with args := {cap.args with all := some true}}
    ApprovalBinding.wire off reasons = ApprovalBinding.wire on reasons ∧
      preview off.args = preview on.args ∧
      edited (literalEdit off.args) original = none ∧
      ∃ result, edited (literalEdit on.args) original = some result := by
  dsimp only [literalEdit,Option.getD_some]
  refine ⟨rfl,rfl,?_,?_⟩
  · cases h : edited ⟨cap.args.oldText,cap.args.newText,false⟩ original with
    | none => rfl
    | some result =>
      have gate := ((edited_iff ..).mp h).2.2.1
      simp only [Bool.false_eq_true,false_or] at gate
      omega
  · apply Exists.intro _
    apply (edited_iff ..).mpr
    exact ⟨nonempty,Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one many),Or.inl rfl,rfl⟩

def view (r : Run) : View :=
  {r.view with missingOnReplace := r.replies.replace == .missing}

def accepted : Effect → ApprovedWrite.Replies → Bool
  | .put op .., replies => ApprovedWrite.returned replies op
  | .remove _, _ => false

/-- Filter actual destination operations by their syscall replies, even if
    subsequent readback or output construction failed. -/
def edits (c : Claim) (r : Run) : List Effect :=
  if admissible c then
    (editCall r.preset (request c r) r.input r.base r.decision r.log r.host (view r)).effects.filter
      (fun e => accepted e r.replies)
  else []

private theorem single_bound (r : Run) (req : EditRequest) (a : ActiveEdit) :
    (((single r.host a.policy a.initial a.version (view r) (.edit req.request)).effects).filter
      (fun e => accepted e r.replies)).length ≤ 1 := by
  cases hr : ready r.host a.policy a.initial a.version (view r) with
  | none => simp_all [single]
  | some actual =>
    generalize ht : transform (.edit req.request) (view r) actual = choice
    cases choice with
    | none => simp_all [single]
    | some bytes =>
      cases hs : (view r).staged with
      | false => simp [single,hr,ht,hs]
      | true =>
        simp only [single,hr,ht,hs,Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Id.run_pure,putEffects,List.filter_map,List.length_map]
        exact ApprovedWrite.operations_bound _ _ _ _

theorem edits_bound (c : Claim) (r : Run) : (edits c r).length ≤ 1 := by
  by_cases pass : admissible c = true
  · cases ha : activate r.preset (request c r) r.input r.base r.decision r.log with
    | none => simp [edits,pass,editCall,ha]
    | some a => simpa [edits,pass,editCall,ha] using single_bound r (request c r) a
  · simp [edits,pass]

def publications (claims : List Claim) (dispatch : Claim → Waterfall.Dispatch) (run : Claim → Run) :=
  ApprovalEffects.publications claims dispatch (fun c => edits c (run c))

theorem one_per_registration (xs : List (Action Args)) (table : Table Args) (claims : List Claim)
    (dispatch : Claim → Waterfall.Dispatch) (run : Claim → Run) (order : claims.Perm (history xs table)) :
    ((publications claims dispatch run).map fun (c,_) => (c.1,c.2.epoch)).Nodup :=
  ApprovalEffects.scheduled_approvals_unique xs table claims dispatch _ (fun c => edits_bound c _) order

/-- A successful destination operation can be traced to its installed approval,
    initial lookup with the captured path, guard, current file contents, literal
    replacement, stored line endings and the actual rechecked destination. -/
theorem publication_origin (xs : List (Action Args)) (claims : List Claim)
    (dispatch : Claim → Waterfall.Dispatch) (run : Claim → Run) (c : Claim) (effect : Effect)
    (order : claims.Perm (history xs (fun _ => ⟨0,none⟩)))
    (hit : (c,effect) ∈ publications claims dispatch run) :
    let r := run c
    let req := request c r
    c.2 ∈ installations c.1 xs ⟨0,none⟩ ∧ admissible c = true ∧
    Waterfall.nativeCount (dispatch c) = 1 ∧
    ∃ a actual input after op, activate r.preset req r.input r.base r.decision r.log = some a ∧
      r.input.initial (r.actor c.2.capture.agent) c.2.capture.args.path = some a.initial ∧
      ready r.host a.policy a.initial a.version (view r) = some actual ∧
      r.view.read actual.key = some input ∧ edited req.request input.text = some after ∧
      effect = .put op actual.key (restore input.crlf after) ∧ ApprovedWrite.returned r.replies op := by
  obtain ⟨member,entered,written⟩ := (ApprovalEffects.scheduled_receipt_iff xs _ claims dispatch
    (fun k => edits k (run k)) order c effect).mp hit
  have installed := authorized_capture_was_installed c.1 xs c.2
    (List.mem_filterMap.mpr ⟨c,member,by simp⟩)
  let r := run c
  let req := request c r
  by_cases pass : admissible c = true
  · refine ⟨installed,pass,entered,?_⟩
    change effect ∈ edits c r at written
    simp only [edits,pass,ite_true] at written
    obtain ⟨issued,ok⟩ := List.mem_filter.mp written
    cases act : activate r.preset req r.input r.base r.decision r.log with
    | none => simp [editCall,← show req = request c r from rfl,act] at issued
    | some a =>
      change effect ∈ (editCall r.preset req r.input r.base r.decision r.log r.host (view r)).effects at issued
      simp only [editCall,act,Option.elim] at issued
      obtain ⟨actual,checked,_,cases'⟩ := single_effect_bound _ _ _ _ _ _ _ issued
      obtain impossible | ⟨op,b,trans,put⟩ := cases'
      · cases impossible.1
      · cases rd : (view r).read actual.key with
        | none => simp [transform,rd] at trans
        | some input =>
          cases edit : edited req.request input.text with
          | none => simp [transform,rd,edit] at trans
          | some after =>
            have bytes : restore input.crlf after = b := by simpa [transform,rd,edit] using trans
            refine ⟨a,actual,input,after,op,rfl,((activation_iff ..).mp act).2.2.1,
              checked,rd,edit,bytes.symm ▸ put,?_⟩
            simpa [put,accepted] using ok
  · simp [edits,pass] at written

/-- Only LF and CRLF counts are observable. A prefix ending inside a UTF-16
    surrogate pair ends with a non-newline code unit, so it adds no line. -/
private def sample (units : Nat) : List Char → List Char
  | [] => []
  | c :: cs =>
    let size := if c.toNat < 65536 then 1 else 2
    if size ≤ units then c :: sample (units-size) cs else []

def readText (raw : String) : Read :=
  let text := (raw.dropPrefix "\uFEFF").toString
  let sampled := String.ofList (sample Pure.aeSample.toNat text.toList)
  let pairs := (sampled.splitOn "\r\n").length-1
  let bare := (sampled.splitOn "\n").length-1-pairs
  ⟨normalize text,Pure.aeCRLF pairs bare⟩

def decode (bytes : ByteArray) : Option Read :=
  if bytes.data.contains 0 then none else (String.fromUTF8? bytes).map readText

def fromDisk (run : Claim → Run) (read : Claim → String → Option ByteArray) (c : Claim) : Run :=
  let r := run c
  {r with view := {r.view with read := fun path => (read c path).bind decode}}

/-- Bytes observed by readForEdit are the filesystem boundary. A committed
    destination contains exactly the captured literal edit applied to their
    decoded contents, with the storage style selected from the source sample. -/
theorem disk_content_origin (xs : List (Action Args)) (claims : List Claim)
    (dispatch : Claim → Waterfall.Dispatch) (run : Claim → Run) (read : Claim → String → Option ByteArray)
    (order : claims.Perm (history xs (fun _ => ⟨0,none⟩))) (c : Claim) (effect : Effect)
    (hit : (c,effect) ∈ publications claims dispatch (fromDisk run read)) :
    c.2 ∈ installations c.1 xs ⟨0,none⟩ ∧ ∃ path bytes raw after op,
      read c path = some bytes ∧ bytes.data.contains 0 = false ∧ String.fromUTF8? bytes = some raw ∧
      edited (literalEdit c.2.capture.args) (readText raw).text = some after ∧
      effect = .put op path (restore (readText raw).crlf after) := by
  obtain ⟨reg,_,_,a,actual,input,after,op,_,_,_,rd,edit,put,_⟩ :=
    publication_origin xs claims dispatch _ c effect order hit
  refine ⟨reg,?_⟩
  change (read c actual.key).bind decode = some input at rd
  cases file : read c actual.key with
  | none => simp [file] at rd
  | some bytes =>
    rw [file] at rd
    change decode bytes = some input at rd
    unfold decode at rd
    cases nul : bytes.data.contains 0 with
    | true => rw [nul] at rd; contradiction
    | false =>
      rw [nul] at rd
      change (String.fromUTF8? bytes).map readText = some input at rd
      cases utf : String.fromUTF8? bytes with
      | none => rw [utf] at rd; contradiction
      | some raw =>
        have eq : readText raw = input := by simpa only [utf,Option.map_some,Option.some.injEq] using rd
        subst input
        exact ⟨actual.key,bytes,raw,after,op,file,nul,utf,edit,put⟩

end HarnessSecurity.ApprovedEdit
