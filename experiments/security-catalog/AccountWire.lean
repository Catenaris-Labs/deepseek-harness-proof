import AccountWatch
import Downlink
import AccountWireLayout
import «AccountWireProgram.types»

namespace HarnessSecurity.AccountWire
open Lean Pure AccountWatch AccountWireLayout

/-- The semantic JSON value and the ordered JSON text passed to WebSocket.send. -/
structure Output where
  value : Json
  text : String
  deriving Inhabited

private def nibble (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48+n else 87+n)

def escapeChar (c : Char) : String := match c.toNat with
  | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 12 => "\\f" | 13 => "\\r"
  | 34 => "\\\"" | 92 => "\\\\"
  | n => if n < 32 then "\\u00" ++ String.ofList [nibble (n/16),nibble (n%16)] else String.singleton c

def quoted (s : String) := "\"" ++ String.join (s.toList.map escapeChar) ++ "\""
def str (s : String) : Output := ⟨toJson s,quoted s⟩
def nilValue : Output := ⟨.null,"null"⟩

/-- AccountWatch represents a JS number by its runtime spelling. The numeric
    lexeme is used only when it actually parses as a complete JSON number. -/
def number (token : String) : Output :=
  match Json.parse token with
  | .ok (.num n) => ⟨.num n,token⟩
  | _ => nilValue

def object (properties : List (String × Output)) : Output :=
  ⟨Json.mkObj (properties.map fun (k,v) => (k,v.value)),
   "{" ++ String.intercalate "," (properties.map fun (k,v) => quoted k ++ ":" ++ v.text) ++ "}"⟩

def ordered (order : List String) (field : String → Option Output) :=
  object (order.filterMap fun k => (field k).map fun v => (k,v))

def allAttemptKeys := ["id","phase","authorizeUrl","expiresAt","errorCode"]
def keyOrder (prior : List String) (u : Progress) :=
  ((prior.erase "authorizeUrl") ++ ["phase"] ++
    u.authorizeUrl.toList.map (fun _ => "authorizeUrl") ++
    u.expiresAt.toList.map (fun _ => "expiresAt") ++ u.errorCode.toList.map (fun _ => "errorCode")).eraseDups

def loginOrder (changes : List Progress) := changes.foldl keyOrder attemptKeys

def fieldOf (a : AccountWatch.Attempt) : String → Option Output
  | "id" => some (str a.id)
  | "phase" => some (str a.phase)
  | "authorizeUrl" => a.authorizeUrl.map str
  | "expiresAt" => a.expiresAt.map number
  | "errorCode" => a.errorCode.map str
  | _ => none

def attempt (keys : List String) (a : AccountWatch.Attempt) :=
  ordered (keys ++ allAttemptKeys).eraseDups (fieldOf a)

def state (keys : List String) (s : StateView) : Output :=
  stateLiteral str object (str s.status) ((s.attempt.map (attempt keys)).getD nilValue)
    (str s.usage) (str s.topUp)

def update (keys : List String) (u : String × StateView) : Output :=
  updateLiteral str object (str u.1) (state keys u.2)

def item (id : String) (v : Output) : Output := itemLiteral str object (str id) v

def finish (id : String) := endLiteral str object (str id)

def failure (id code message : String) (details : Output) : Output :=
  failureLiteral str object (str id) (remoteReason str object (str code) (str message) details)

def ordinaryFailure (id message : String) : Output :=
  failureLiteral str object (str id) (ordinaryReason str object (str message))

theorem ordinary_failure_fields (id message : String) :
    ordinaryFailure id message = failure id cwInternal message (object []) := rfl

/-- Check the generated constructors against the public schema. A changed
    expression can change a value even when the field names stay identical. -/
theorem state_public_schema (keys : List String) (s : StateView) :
    (state keys s).value = Json.mkObj [
      ("status",toJson s.status),
      ("attempt",((s.attempt.map (attempt keys)).getD nilValue).value),
      ("links",Json.mkObj [("usageUrl",toJson s.usage),("topUpUrl",toJson s.topUp)])] := rfl

theorem update_public_schema (keys : List String) (tag : String) (s : StateView) :
    (update keys (tag,s)).value = Json.mkObj [("type",toJson tag),("state",(state keys s).value)] := rfl

theorem remote_failure_schema (id code message : String) (details : Output) :
    (failure id code message details).value = DownlinkWire.failure id
      (Json.mkObj [("code",toJson code),("message",toJson message),("details",details.value)]) := rfl

theorem attempt_fields (a : AccountWatch.Attempt) (k : String) (v : Output) (found : fieldOf a k = some v) :
    k ∈ allAttemptKeys := by
  unfold fieldOf at found
  split at found <;> simp_all [allAttemptKeys]

theorem waiting_order (keys : List String) (url expiry : String) :
    keyOrder keys ⟨"waiting-browser",some url,some expiry,none⟩ =
      ((keys.erase "authorizeUrl") ++ waitingKeys).eraseDups := by simp [keyOrder,waitingKeys]

theorem failed_order (keys : List String) (code : String) :
    keyOrder keys ⟨"failed",none,none,some code⟩ =
      ((keys.erase "authorizeUrl") ++ failedKeys).eraseDups := by simp [keyOrder,failedKeys]

theorem semantic_item (id : String) (v : Output) :
    (item id v).value = DownlinkWire.item id (some v.value) := rfl

theorem round_trip (id : String) (valid : id.isEmpty = false) (v : Output) :
    Downlink.parseItem (item id v).value = some (id,some v.value) := by
  rw [semantic_item]; exact Downlink.round_trip _ valid _

/-- Which public property order was observed when each view was formed. -/
def frames (id : String) (orders : Nat → List String) (updates : List (String × StateView)) :=
  updates.zipIdx.map fun (u,n) => item id (update (orders n) u)

/-- Finish only on an observed normal end. A finite prefix can still be open.
    Store errors may carry an arbitrary public error message. -/
inductive Ending | pending | ended | cancelled | ordinaryError (message : String)
  | remoteError (code message : String) (details : Output)

def terminal (id : String) : Ending → Option Output
  | .pending | .cancelled => none
  | .ended => some (finish id)
  | .ordinaryError msg => some (ordinaryFailure id msg)
  | .remoteError code msg details => some (failure id code msg details)

def storeTerminal (error : Option String) (other : Ending) (storeError : Ending) :=
  match error with
  | some "storage" => Ending.ordinaryError "account: storage"
  | some "read-error" => storeError
  | _ => other

def wire (reads : Nat → AccountIdentity.Slot) (rs : List Round) (id : String)
    (orders : Nat → List String) (other ioFailure : Ending) :=
  let t := watch reads rs
  frames id orders t.updates ++ (terminal id (storeTerminal t.error other ioFailure)).toList

theorem utf8_substitution (reads reads' : Nat → AccountIdentity.Slot) (rs : List Round) (id : String)
    (orders : Nat → List String) (other ioFailure : Ending)
    (same : ∀ n, storage (reads n) = storage (reads' n)) :
    (wire reads rs id orders other ioFailure).map (fun o => o.text.toUTF8) =
    (wire reads' rs id orders other ioFailure).map (fun o => o.text.toUTF8) := by
  simp only [wire,whole_watch_substitution reads reads' rs same]

def consumer (r : Downlink.ClientRead) (socket slot : Nat)
    (disposed mounted : Bool) (j : Json) : Option Json := do
  let (destination, v) ← Downlink.clientValueFromAst r socket j
  if destination = slot && cwHandle disposed false mounted = "yield" then v else none

theorem consumer_item (r : Downlink.ClientRead) (socket slot : Nat) (id : String) (valid : id.isEmpty = false)
    (disposed mounted : Bool) (v : Output) (seen : Json) :
    consumer r socket slot disposed mounted (item id v).value = some seen ↔
      r.current = some socket ∧ r.registered id = some slot ∧ r.inboxAccepts slot = true ∧
      r.abortedAtYield slot = false ∧ disposed = false ∧ mounted = true ∧ seen = v.value := by
  simp only [consumer,Downlink.client_projection,semantic_item,Downlink.clientValue,Downlink.round_trip id valid]
  cases current : r.current <;> cases reg : r.registered id <;> cases disposed <;> cases mounted <;>
    simp [reg,cwHandle]
  all_goals grind

theorem client_read_origin (reads : Nat → AccountIdentity.Slot) (rs : List Round)
    (r : Downlink.ClientRead) (socket slot : Nat) (id : String) (valid : id.isEmpty = false)
    (orders : Nat → List String) (disposed mounted : Bool) (j : Output) (seen : Json)
    (queued : j ∈ frames id orders (watch reads rs).updates)
    (delivered : consumer r socket slot disposed mounted j.value = some seen) :
    disposed = false ∧ mounted = true ∧ ∃ k ∈ rs, ∃ n i u,
      AccountWatch.fromStatus (storage (reads n)) k.attempt = .ok u.2 ∧
      awDiscard k.changed k.abortedAfter k.closedAfter = false ∧ seen = (update (orders i) u).value := by
  obtain ⟨⟨u,i⟩,pos,rfl⟩ := List.mem_map.mp queued
  obtain ⟨_,_,_,_,open_,live,value⟩ := (consumer_item _ _ _ _ valid _ _ _ _).mp delivered
  have belongs : u ∈ (watch reads rs).updates := by
    exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp pos)
  obtain ⟨k,mem,n,_,_,unchanged,ok⟩ := read_evidence (storage ∘ reads) rs awInitial 0 u belongs
  exact ⟨open_,live,k,mem,n,i,u,ok,unchanged,value⟩

/-- A stream terminator can complete or reject a pending read, but can never
    produce a successful item at the handle. -/
theorem terminal_no_item (id : String) (e : Ending) (j : Output)
    (member : j ∈ (terminal id e).toList) : Downlink.parseItem j.value = none := by
  cases e <;> simp [terminal] at member <;> subst j <;> rfl

/-- The socket can suppress a frame. Any item actually read after an ordered
    physical write still came from a successful, current account state read. -/
theorem socket_read_origin (reads : Nat → AccountIdentity.Slot) (rs : List Round)
    (r : Downlink.ClientRead) (socket slot : Nat) (id : String) (valid : id.isEmpty = false)
    (orders : Nat → List String) (other io : Ending) (ops : List (Downlink.Op Output))
    (queued : (ops.flatMap Downlink.encoded).Sublist (wire reads rs id orders other io))
    (disposed mounted : Bool) (j : Output) (seen : Json)
    (sent : j ∈ Downlink.writes ⟨[],false⟩ ops)
    (delivered : consumer r socket slot disposed mounted j.value = some seen) :
    disposed = false ∧ mounted = true ∧ ∃ k ∈ rs, ∃ n i u,
      AccountWatch.fromStatus (storage (reads n)) k.attempt = .ok u.2 ∧
      awDiscard k.changed k.abortedAfter k.closedAfter = false ∧ seen = (update (orders i) u).value := by
  have h := (Downlink.written_in_order ⟨[],false⟩ ops).subset sent
  have origin := queued.subset (by simpa using h : j ∈ ops.flatMap Downlink.encoded)
  rcases List.mem_append.mp origin with data | control
  · exact client_read_origin _ _ _ _ _ _ valid _ _ _ _ _ data delivered
  · have empty := terminal_no_item _ _ _ control
    simp [consumer,Downlink.clientValueFromAst,empty] at delivered

/-- Each submit consumes the next logical frame; drains and write completions
    may occur at any point in the physical connection's schedule. -/
inductive Tick | submit | start (socketOpen : Bool) | release

def schedule (input : List Output) : List Tick → List (Downlink.Op Output)
  | [] => []
  | .submit :: ts => .put input.head? :: schedule input.tail ts
  | .start b :: ts => .start b :: schedule input ts
  | .release :: ts => .release :: schedule input ts

theorem scheduled_order (input : List Output) (ts : List Tick) :
    ((schedule input ts).flatMap Downlink.encoded).Sublist input := by
  induction ts generalizing input with
  | nil => simp [schedule]
  | cons t ts ih =>
    cases t with
    | submit =>
      cases input with
      | nil => simpa [schedule,Downlink.encoded] using ih []
      | cons h tail => simpa [schedule,Downlink.encoded] using (ih tail).cons_cons h
    | start b => simpa [schedule,Downlink.encoded] using ih input
    | release => simpa [schedule,Downlink.encoded] using ih input

/-- Direct substitution at credential-read time, up to the payload bytes of
    physical application writes. Public metadata, error payloads and the
    interleaving (including closed-socket drops) are held fixed. -/
theorem written_token_bytes (fs : Nat → AccountRoute.Fields) (left right : Nat → String)
    (rs : List Round) (id : String) (orders : Nat → List String) (other io : Ending)
    (ts : List Tick) (valid : ∀ n, (left n).isEmpty = (right n).isEmpty) :
    let written := fun (token : Nat → String) =>
      let stream := wire (fun n => .entry {fs n with token := some (token n)}) rs id orders other io
      (Downlink.writes ⟨[],false⟩ (schedule stream ts)).map (fun j => j.text.toUTF8)
    written left = written right := by
  simp only [wire,watch_token_substitution fs left right rs valid]

/-- The host passes an ordinary store exception's message into the public
    frame. The source of that message is an explicit confidentiality premise. -/
theorem ordinary_error_message (id message : String) :
    ((ordinaryFailure id message).value.getObjVal? "error").bind
      (fun reason => reason.getObjVal? "message") = .ok (toJson message) := rfl

end HarnessSecurity.AccountWire
