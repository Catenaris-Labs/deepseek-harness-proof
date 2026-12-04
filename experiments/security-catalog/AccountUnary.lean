import AccountWire
import AccountUnaryData
import «AccountUnaryProgram.types»

namespace HarnessSecurity.AccountUnary
open Lean Pure AccountWire AccountWatch AccountUnaryData

/-- Evaluate Typert's resolved AccountView type graph with the binary-leaf test. -/
def binaryResult : Bool := foldStateResult (fun _ => false) (fun _ => false) true List.or
  (fun xs => (xs.map fun m => m.2.2).or)

theorem state_codec : binaryResult = false ∧ auOmitEncoder binaryResult = true ∧ strictEncodeHook = false ∧ strictDecodeHook = false := by decide

structure Projected where
  payload : Output
  attachments : List (List String)

def leaf (o : Output) : Projected := ⟨o,[]⟩

def binaryLeaf : Projected := ⟨nilValue,[[]]⟩

/-- Object branch of encodeRuntimeResult for the enumerable own public data fields.
    Attachment entries retain their path relative to the enclosing object. -/
def collect (fs : List (String × Projected)) : Projected :=
  ⟨object (fs.map fun (k,x) => (k,x.payload)),
   fs.flatMap fun (k,x) => x.attachments.map (k :: ·)⟩

theorem collect_plain (fs : List (String × Output)) :
    collect (fs.map fun (k,x) => (k,leaf x)) = leaf (object fs) := by
  simp [collect,leaf,List.map_map,Function.comp_def]
  grind

def attemptProjection (keys : List String) (a : Attempt) :=
  let fields := (keys ++ allAttemptKeys).eraseDups.filterMap fun k => (fieldOf a k).map fun v => (k,v)
  collect (fields.map fun (k,v) => (k,leaf v))

theorem attempt_plain (keys : List String) (a : Attempt) :
    attemptProjection keys a = leaf (attempt keys a) := collect_plain _

def project (keys : List String) (s : StateView) :=
  AccountWireLayout.stateLiteral (fun v => leaf (str v)) collect (leaf (str s.status))
    ((s.attempt.map (attemptProjection keys)).getD (leaf nilValue)) (leaf (str s.usage)) (leaf (str s.topUp))

theorem state_plain (keys : List String) (s : StateView) :
    project keys s = leaf (state keys s) := by
  rcases s with ⟨status,a,usage,topUp⟩
  cases a <;> simp [project,state,AccountWireLayout.stateLiteral,attempt_plain,collect,leaf]

def flag (b : Bool) : Output := ⟨toJson b,if b then "true" else "false"⟩

def encode (strict : Bool) (keys : List String) (s : StateView) :=
  if auStrict (if strict then "strict" else "src-json") then leaf (state keys s) else project keys s

theorem encoding_modes (strict : Bool) (keys : List String) (s : StateView) :
    encode strict keys s = leaf (state keys s) := by cases strict <;> simp [encode,auStrict,state_plain]

inductive StoreFailure | ordinary (message : String) | remote (code message : String) (details : Output)

def errorReason : StoreFailure → Output
  | .ordinary msg => AccountWireLayout.ordinaryReason str object (str msg)
  | .remote code msg details => AccountWireLayout.remoteReason str object (str code) (str msg) details

def reply (strict : Bool) (keys : List String) (s : StateView) (id : String) : Option Output :=
  let x := encode strict keys s
  if auJson x.attachments.isEmpty x.attachments.length then
    some (httpSuccess str object (str id) (successLiteral str object flag x.payload))
  else none

def failed (id : String) (e : StoreFailure) : Output :=
  httpFailure str object (str id) (AccountUnaryData.failureLiteral str object flag (errorReason e))

def request (strict : Bool) (keys : List String) (slot : AccountIdentity.Slot) (a : Option Attempt)
    (id : String) (storeError : StoreFailure) : Option Output :=
  match view slot a with
  | .ok s => reply strict keys s id
  | .error e => some (failed id (if e = "storage" then .ordinary "account: storage" else storeError))

theorem field_origin (a : Attempt) (k : String) (o : Output) (selected : fieldOf a k = some o) :
    (∃ v, o = str v) ∨ (∃ t, o = number t) := by
  unfold fieldOf at selected
  split at selected <;> simp_all <;> grind

theorem json_success (strict : Bool) (keys : List String) (s : StateView) (id : String) :
    reply strict keys s id = some (httpSuccess str object (str id)
      (successLiteral str object flag (state keys s))) := by simp [reply,encoding_modes,leaf,auJson]

theorem response_bytes (strict : Bool) (keys : List String) (a : Option Attempt) (id : String)
    (storeError : StoreFailure) (l r : AccountIdentity.Slot) (same : storage l = storage r) :
    (request strict keys l a id storeError).map (fun o => o.text.toUTF8) =
    (request strict keys r a id storeError).map (fun o => o.text.toUTF8) := by simp only [request,view,same]

theorem token_bytes (strict : Bool) (keys : List String) (a : Option Attempt) (id : String)
    (err : StoreFailure) (f : AccountRoute.Fields) (l r : String) (same : l.isEmpty = r.isEmpty) :
    (request strict keys (.entry {f with token := some l}) a id err).map (fun o => o.text.toUTF8) =
    (request strict keys (.entry {f with token := some r}) a id err).map (fun o => o.text.toUTF8) :=
  response_bytes _ _ _ _ _ _ _ (view_substitution _ _ _ same)

/-- Observe a successful browser value, after decoding the ordinary JSON
    response. The active signal is checked both in the carrier and in the API. -/
def browserValue (j : Json) (expected : String) (carrierLive mounted callerLive : Bool) : Option Json := do
  let tag ← (j.getObjVal? "type").toOption
  let id ← (j.getObjVal? "rpcId").toOption >>= (·.getStr?.toOption)
  let result ← (j.getObjVal? "result").toOption
  let ok ← (result.getObjVal? "ok").toOption
  if tag.getStr?.toOption == some "server-response" && ok.getBool?.toOption == some true && carrierLive &&
      !auMismatch id expected && !auWithdrawn mounted && callerLive then
    (result.getObjVal? "value").toOption
  else none

theorem input_substitution (strict : Bool) (keys : List String) (slot other : AccountIdentity.Slot)
    (a : Option Attempt) (id : String) (err : StoreFailure) (same : storage slot = storage other) :
    request strict keys slot a id err = request strict keys other a id err := by
  simp only [request,view,same]

theorem browser_success (id expected : String) (o : Output) (cl mounted live : Bool) :
    browserValue (httpSuccess str object (str id) (successLiteral str object flag o)).value expected cl mounted live =
      (if cl && (id == expected) && mounted && live then some o.value else none) := by
  change (if _ && _ && cl && !auMismatch id expected && !auWithdrawn mounted && live then some o.value else none) = _
  change (if true && true && cl && !auMismatch id expected && !auWithdrawn mounted && live then some o.value else none) = _
  by_cases h : id = expected <;> simp [auMismatch,auWithdrawn,h]

theorem browser_failure (id expected : String) (e : StoreFailure) (cl mounted live : Bool) :
    browserValue (failed id e).value expected cl mounted live = none := by
  change (if true && false && cl && !auMismatch id expected && !auWithdrawn mounted && live then (none : Option Json) else none) = none
  simp

/-- The browser rebuilds a RemoteError only after the wire parser has
    accepted string code and message and an object-valued details field. -/
def browserReason (j : Json) (expected : String) (cl mounted live : Bool) : Option Json := do
  let tag ← (j.getObjVal? "type").toOption >>= (·.getStr?.toOption)
  let id ← (j.getObjVal? "rpcId").toOption >>= (·.getStr?.toOption)
  let result ← (j.getObjVal? "result").toOption
  let ok ← (result.getObjVal? "ok").toOption >>= (·.getBool?.toOption)
  let reason ← (result.getObjVal? "error").toOption
  let code ← (reason.getObjVal? "code").toOption >>= (·.getStr?.toOption)
  let message ← (reason.getObjVal? "message").toOption >>= (·.getStr?.toOption)
  let details ← (reason.getObjVal? "details").toOption
  if tag == "server-response" && !ok && cl && !auMismatch id expected && !auWithdrawn mounted && live &&
      details.getObj?.isOk then
    some (clientReason toJson Json.mkObj (toJson code) (toJson message) details)
  else none

def failureParts : StoreFailure → String × String × Output
  | .ordinary msg => (cwInternal,msg,object [])
  | .remote code msg details => (code,msg,details)

theorem client_error_fields (id expected : String) (e : StoreFailure) (cl mounted live : Bool) :
    browserReason (failed id e).value expected cl mounted live =
      (if cl && (id == expected) && mounted && live && (failureParts e).2.2.value.getObj?.isOk then
        some (errorReason e).value else none) := by
  cases e with
  | ordinary msg =>
    change (if true && true && cl && !auMismatch id expected && !auWithdrawn mounted && live && true
      then some _ else none) = (if cl && (id == expected) && mounted && live && true then some _ else none)
    by_cases h : id = expected <;> simp [auMismatch,auWithdrawn,h]
    all_goals rfl
  | remote code msg details =>
    change (if true && true && cl && !auMismatch id expected && !auWithdrawn mounted && live && details.value.getObj?.isOk
      then some _ else none) = (if cl && (id == expected) && mounted && live && details.value.getObj?.isOk then some _ else none)
    by_cases h : id = expected <;> simp [auMismatch,auWithdrawn,h]
    all_goals rfl

theorem delivered_origin (strict : Bool) (keys : List String) (slot : AccountIdentity.Slot)
    (a : Option Attempt) (id expected : String) (err : StoreFailure) (cl mounted live : Bool) (v : Json) :
    ((request strict keys slot a id err).bind (fun o => browserValue o.value expected cl mounted live) = some v) ↔
      cl = true ∧ id = expected ∧ mounted = true ∧ live = true ∧
      ∃ s, view slot a = .ok s ∧ (state keys s).value = v := by
  cases h : view slot a with
  | error msg => simp [request,h,browser_failure]
  | ok s => simp [request,h,json_success,browser_success]; grind

structure Observation where
  body : Option ByteArray
  stateValue : Option Json
  remoteFailure : Option Json

def observe (strict : Bool) (keys : List String) (slot : AccountIdentity.Slot) (a : Option Attempt)
    (id expected : String) (err : StoreFailure) (cl mounted live : Bool) : Observation :=
  let res := request strict keys slot a id err
  ⟨res.map (fun o => o.text.toUTF8),
   res.bind (fun o => browserValue o.value expected cl mounted live),
   res.bind (fun o => browserReason o.value expected cl mounted live)⟩

/-- Simultaneous disclosure for both HTTP outcomes and both supported
    descriptor routes, including arbitrary credential substitutions which
    preserve the storage classification. -/
theorem whole_observation (lmode rmode : Bool) (keys : List String) (l r : AccountIdentity.Slot)
    (a : Option Attempt) (id expected : String) (err : StoreFailure) (cl mounted live : Bool)
    (same : storage l = storage r) :
    observe lmode keys l a id expected err cl mounted live =
    observe rmode keys r a id expected err cl mounted live := by
  unfold observe
  rw [input_substitution lmode keys l r a id err same]
  cases h : view r a <;> simp only [request,h,json_success]

end HarnessSecurity.AccountUnary
