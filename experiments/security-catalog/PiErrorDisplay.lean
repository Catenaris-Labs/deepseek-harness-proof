import PiAuthHeaders
import PiSessionAudit
import SpillStorage
import «PiErrorDisplayProgram.types»

namespace HarnessSecurity.PiErrorDisplay
open PiBody PiJSONWire Pure

abbrev Units := List Nat
abbrev units := SpillStorage.jsUnits

def containsUnits (text needle : Units) : Bool :=
  match text with
  | [] => needle.isEmpty
  | c::cs => needle.isPrefixOf (c::cs) || containsUnits cs needle

def capped (text : Units) : Units :=
  let cap := piErrCap.toNat
  if text.length ≤ cap then text else
    text.take cap ++ units (piErrTruncated (toString (text.length - cap)))

/-- The host supplies the result of safeJSON and the response text (or the
    read error's message). undef denotes a parse failure. Status is a nonzero
    HTTP error status on the ordinary SDK path. -/
structure Reply where
  status : Nat
  raw : String
  parsed : Value

def sdkError (r : Reply) : Value :=
  match r.parsed with
  | .obj _ | .arr _ => (r.parsed.get "error").coalesce r.parsed
  | _ => .undef

def sdkText (r : Reply) : String :=
  let e := sdkError r
  let message := e.get "message"
  let msg := if message.truth then
    match message with | .str s => s | x => text x
    else if e.truth then text e else if r.parsed.truth then "" else r.raw
  if msg.isEmpty then toString r.status ++ " status code (no body)"
  else toString r.status ++ " " ++ msg

def body (r : Reply) : Option Units :=
  match sdkError r with
  | .obj (p::ps) => some (capped (units (JsText.trim (text (.obj (p::ps))))))
  | _ => none

def detail (r : Reply) :=
  let msg := units (sdkText r)
  let b := body r
  let carries := b.all (containsUnits msg)
  if piErrUseMessage carries false b.isNone then msg else b.getD []

def hinted (s : Units) : Units :=
  if containsUnits s (units piErrMarker1) then s ++ units piErrSuffix1
  else if containsUnits s (units piErrMarker2) then s ++ units piErrSuffix2
  else s

structure Display where
  reason : String
  message : Units
  deriving BEq, DecidableEq

def display (provider : String) (aborted : Bool) (r : Reply) : Display :=
  ⟨piErrReason aborted, hinted (units (piErrLead provider (toString r.status)) ++ detail r)⟩

/-- A request which actually passes the header projection and subsequently
    receives this terminal SDK HTTP error reaches the adapter's catch block. -/
def onFailure (i : PiAuthHeaders.Input) (provider : String) (aborted : Bool) (r : Reply) :=
  (PiAuthHeaders.wire i).map (fun _ => display provider aborted r)

theorem credential_substitution (a b : PiAuthHeaders.Input) (ha hb : Option String)
    (left : PiAuthHeaders.wire a = some ha) (right : PiAuthHeaders.wire b = some hb)
    (provider : String) (aborted : Bool) (r : Reply) :
    onFailure a provider aborted r = onFailure b provider aborted r := by
  simp [onFailure,left,right]

/-- A truthy parsed payload suppresses the raw-text fallback before APIError
    construction, so different JSON whitespace cannot change the display. -/
theorem parsed_reply (status : Nat) (x : Value) (truthy : x.truth = true)
    (a b provider : String) (aborted : Bool) :
    display provider aborted ⟨status,a,x⟩ = display provider aborted ⟨status,b,x⟩ := by
  simp [display,detail,sdkText,body,sdkError,truthy]

theorem plain_reply (status : Nat) (raw provider : String) (nonempty : raw.isEmpty = false)
    (aborted : Bool) :
    (display provider aborted ⟨status,raw,.undef⟩).message =
      hinted (units (piErrLead provider (toString status)) ++ units (toString status ++ " " ++ raw)) := by
  simp [display,detail,body,sdkError,sdkText,Value.get,Value.truth,piErrUseMessage,nonempty]

theorem clipped_body (s : Units) (long : piErrCap.toNat < s.length) :
    (capped s).take piErrCap.toNat = s.take piErrCap.toNat := by
  simp [capped,Nat.not_le_of_lt long,Nat.le_of_lt long]

theorem abort_reason (provider : String) (r : Reply) :
    (display provider true r).reason = "aborted" ∧
    (display provider true r).message = (display provider false r).message := ⟨rfl,rfl⟩

/-- Requests issued by this delivery only. The token refers to the original
    message occurrence, including its stop reason and error text. -/
def deliveredRows (s : PiSessionAudit.State) (id : Nat) :=
  let next := PiSessionAudit.step s ⟨"message_end","assistant",id⟩
  PiSessionAudit.written (next.requests.drop s.requests.length)

theorem journal_rows (s : PiSessionAudit.State) (id : Nat) :
    let r : PiSessionAudit.Row := ⟨"message","assistant",id⟩
    deliveredRows s id = if s.flushed then [r] else s.memory ++ [r] := by
  let r : PiSessionAudit.Row := ⟨"message","assistant",id⟩
  have row : PiSessionAudit.entry ⟨"message_end","assistant",id⟩ = some r :=
    (PiSessionAudit.entry_exact ..).mpr ⟨rfl,Or.inr ⟨by simp,rfl⟩⟩
  have chat : PiSessionAudit.hasChat (s.memory ++ [r]) = true := by
    simp [PiSessionAudit.hasChat,r,sessionConversation]
  cases ready : s.flushed with
  | true =>
    simp [deliveredRows,PiSessionAudit.step,row,PiSessionAudit.subsequent_write _ _ ready,
      PiSessionAudit.written,r]
  | false =>
    simp [deliveredRows,PiSessionAudit.step,row,PiSessionAudit.first_write_sequence _ _ ready chat,
      PiSessionAudit.written,List.append_assoc,List.filterMap_map,r]

/-- Interpret each written occurrence using its message payload. The
    lookup premise expresses normal forwarding of the provider result. -/
theorem last_written_display (s : PiSessionAudit.State) (id : Nat)
    (lookup : Nat → Option Display) (p : String) (a : Bool) (r : Reply)
    (delivered : lookup id = some (display p a r)) :
    ((deliveredRows s id).map (fun row => lookup row.token)).getLast? =
      some (some (display p a r)) := by
  rw [journal_rows]
  cases s.flushed <;> simp [delivered]

end HarnessSecurity.PiErrorDisplay
