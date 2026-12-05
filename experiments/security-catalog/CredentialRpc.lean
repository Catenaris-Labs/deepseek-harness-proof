import AccountUnary
import Credentials
import CredentialRpcData
import «CredentialRpcProgram.types»

namespace HarnessSecurity.CredentialRpc
open AccountWire CredentialRpcData

inductive Change
  | set (value : String)
  | unset

private def identStart (c : Char) := c.isAlpha || c == '_'

def validRef (s : String) := match s.toList with
  | [] => false
  | h :: t => identStart h && t.all (fun c => identStart c || c.isDigit)

private def issues (ref : String) (c : Change) : List String :=
  (if validRef ref then [] else [refIssue]) ++
  match c with
  | .set value => if value.isEmpty then [valueIssue] else []
  | .unset => []

private def issueDetails (xs : List String) : Output :=
  object [("issues",⟨.arr (xs.map (fun s => (Lean.Json.parse s).toOption.getD .null)).toArray,
    "[" ++ String.intercalate "," xs ++ "]"⟩)]

structure Reason where
  code : String
  message : String
  details : Output

/-- After admission of string arguments. A provider's observable error message is
    the JS Error.message or String(thrown) projection. Its cause stays local. -/
private def classify (ref endpointName : String) (invalid : List String) (mounted : Bool)
    (providerMessage : Option String) : Option Reason :=
  if !invalid.isEmpty then
    some ⟨badCode,badPrefix ++ endpointName,issueDetails invalid⟩
  else if !mounted then some ⟨missingCode,missingMessage,object []⟩
  else providerMessage.map fun msg => ⟨rejected,msg,object [("ref",str ref)]⟩

def reason (ref : String) (c : Change) (mounted : Bool) (providerMessage : Option String) :=
  let endpointName := match c with | .set _ => "credentials.set" | .unset => "credentials.unset"
  classify ref endpointName (issues ref c) mounted providerMessage

def wire (id : String) (err : Option Reason) : Output :=
  match err with
  | none => AccountUnaryData.httpSuccess str object (str id) (object [("ok",AccountUnary.flag true)])
  | some r => AccountUnary.failed id (.remote r.code r.message r.details)

def modelsMessage (r : Option Reason) := r.map Reason.message

theorem successful_set (ref key : String) (valid : validRef ref = true) (nonempty : key.isEmpty = false) :
    reason ref (.set key) true none = none := by simp [reason,classify,issues,valid,nonempty]

theorem refused_set (ref key msg : String) (valid : validRef ref = true) (nonempty : key.isEmpty = false) :
    reason ref (.set key) true (some msg) = some ⟨rejected,msg,object [("ref",str ref)]⟩ := by
  simp [reason,classify,issues,valid,nonempty]

theorem set_value_substitution (ref l r : String) (mounted : Bool) (msg : Option String)
    (sameShape : l.isEmpty = r.isEmpty) :
    reason ref (.set l) mounted msg = reason ref (.set r) mounted msg := by
  simp only [reason,issues,sameShape]

theorem wire_and_models_substitution (ref id l r : String) (mounted : Bool) (msg : Option String)
    (sameShape : l.isEmpty = r.isEmpty) :
    let left := reason ref (.set l) mounted msg
    let right := reason ref (.set r) mounted msg
    (wire id left).text.toUTF8 = (wire id right).text.toUTF8 ∧ modelsMessage left = modelsMessage right := by
  simp [set_value_substitution ref l r mounted msg sameShape]

/-- One read's completion. A stale sequence or changed selection suppresses
    installation of this result into the badge, but still returns its views. -/
structure Read where
  started : Bool
  disposed : Bool
  ok : Bool
  sequence : Int
  latest : Int
  sameSelection : Bool

def returnsViews (r : Read) := r.started && !Pure.cwReadStops r.disposed r.ok

def canInstall (r : Read) := returnsViews r && !Pure.cwStale r.sequence r.latest && r.sameSelection

/-- Outer none denotes a thrown set promise. A resolved RPC carries its own ok
    bit. The key-only form keeps the draft on a throw or an unsuccessful read. -/
def clearsDraft (setReply : Option Bool) (r : Read) (writtenView : Option Bool) : Bool :=
  setReply.isSome && returnsViews r && writtenView.getD false

theorem resolved_set_status (r : Read) (v : Option Bool) :
    clearsDraft (some false) r v = clearsDraft (some true) r v := rfl

theorem clear_iff (reply : Option Bool) (r : Read) (v : Option Bool) :
    clearsDraft reply r v = true ↔ reply.isSome = true ∧ r.started = true ∧
      r.disposed = false ∧ r.ok = true ∧ v = some true := by
  rcases r with ⟨s,d,o,seq,latest,sel⟩
  cases v with
  | none => simp [clearsDraft]
  | some b =>
    cases b
    · simp [clearsDraft]
    · simp [clearsDraft,returnsViews,Pure.cwReadStops]

theorem stale_read (r : Read) (stale : r.sequence ≠ r.latest) :
    canInstall r = false := by simp [canInstall,Pure.cwStale,stale]

theorem stock_readback (reply : Bool) (r : Read) (e : Credentials.StoreEntry)
    (live : returnsViews r = true) :
    clearsDraft (some reply) r (some (Credentials.describe e).configured) =
      (e.stored.isSome || e.inherited.isSome || e.fallback.isSome) := by
  rcases e with ⟨(_|s),(_|i),(_|f)⟩ <;> simp [clearsDraft,Credentials.describe,live]

theorem inherited_key_after_refusal (r : Read) (oldKey : Credentials.Units)
    (live : returnsViews r = true) :
    clearsDraft (some false) r (some (Credentials.describe ⟨none,some oldKey,none⟩).configured) = true := by
  rw [stock_readback _ _ _ live]
  rfl

end HarnessSecurity.CredentialRpc
