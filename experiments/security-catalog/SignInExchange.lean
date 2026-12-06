import AccountWire
import RecordMutation
import «SignInExchangeProgram.types»

namespace HarnessSecurity.SignInExchange
open Lean Pure AccountWatch

/-- Input is a string field of a decoded JSON exchange response. The source's
    regex accepts precisely nonempty strings of printable, non-space ASCII. -/
def tokenOK (token : String) :=
  !token.isEmpty && token.toList.all (fun ch => signInTokenChar (Int.ofNat ch.toNat))

structure Page where
  origin : String
  scheme : String
  path : String
  user : Bool := false
  password : Bool := false
  fragment : Bool := false
  /-- URL.href after the checked public page has its login_source set. -/
  returnURL : String

def admissible (origin : String) (rewrite : Bool) : Option Page → Bool
  | none => false
  | some p => !signInBadPage (signInOrigin p.origin origin rewrite p.scheme)
      p.path "/dsh/authorized" p.user p.password p.fragment

/-- Facts at the write boundary and at the subsequent check. Update events
    can also come from another writer. A throwing description has no value. -/
structure Gate where
  aborted : Bool
  active : Option Nat
  signal : Nat

def Gate.canWrite (g : Gate) := !g.aborted && !signInStale g.active.isSome (g.active == some g.signal)

theorem commit_capability (g : Gate) : g.canWrite = true ↔ g.aborted = false ∧ g.active = some g.signal := by
  cases g with
  | mk aborted active signal => cases active <;> simp [Gate.canWrite,signInStale]

structure Store where
  gate : Gate
  writeReturned : Bool
  updates : List String
  described : Option Bool
  descriptionError : String := "protocol"

structure Exchange where
  origin : String
  rewrite : Bool
  page : Option Page
  withdrew : Bool
  expiredAtCheck : Bool
  store : Store

inductive Exit | cancelled | protocol | expired | storage | confirmed | reported (code : String) deriving DecidableEq, Repr

def reachedCommit (x : Exchange) (token : String) :=
  !x.withdrew && tokenOK token && admissible x.origin x.rewrite x.page && !x.expiredAtCheck

def finish (x : Exchange) (token : String) : Exit :=
  if x.withdrew then .cancelled
  else if !tokenOK token || !admissible x.origin x.rewrite x.page then .protocol
  else if x.expiredAtCheck then .expired
  else if !x.store.gate.canWrite || !x.store.writeReturned then .storage
  else if x.store.updates.contains signInKey && x.store.described == some true then .confirmed
  else if x.store.updates.contains signInKey && x.store.described.isNone then .reported x.store.descriptionError
  else .protocol

structure Write where
  key : String
  kind : String
  version : Int
  token : String
  issuer : String
  deriving DecidableEq, Repr

/-- A call to modifyRecord, including one whose promise later rejects. -/
def writing (x : Exchange) (token : String) : Option Write :=
  if reachedCommit x token && x.store.gate.canWrite then
    some ⟨signInKey,signInRecordKind,signInRecordVersion,signInRecordToken token,signInRecordIssuer x.origin⟩
  else none

theorem writes_exactly (x : Exchange) (token : String) (w : Write) :
    writing x token = some w ↔ reachedCommit x token = true ∧ x.store.gate.canWrite = true ∧
      w = ⟨"deepseek-account-platform/default","grant",1,token,x.origin⟩ := by
  simp [writing,signInKey,signInRecordKind,signInRecordVersion,signInRecordToken,signInRecordIssuer]
  grind

theorem confirmed_iff (x : Exchange) (token : String) :
    finish x token = .confirmed ↔ reachedCommit x token = true ∧ x.store.gate.canWrite = true ∧
    x.store.writeReturned = true ∧ signInKey ∈ x.store.updates ∧ x.store.described = some true := by
  simp [finish,reachedCommit]
  split_ifs <;> simp_all <;> grind

theorem confirmed_write (x : Exchange) (token : String) (hit : finish x token = .confirmed) :
    writing x token = some ⟨"deepseek-account-platform/default","grant",1,token,x.origin⟩ :=
  let h := (confirmed_iff ..).mp hit
  (writes_exactly ..).mpr ⟨h.1,h.2.1,rfl⟩

def settlement : Exit → String
  | .confirmed => "authorized"
  | .cancelled => "cancelled"
  | _ => "failed"

def lastProgress (outcome : Exit) : Progress :=
  match outcome with
  | .confirmed | .cancelled => ⟨signInEndPhase (settlement outcome),none,none,none⟩
  | .reported code => ⟨signInErrorPhase code,none,none,some code⟩
  | .protocol | .storage | .expired =>
    let code := match outcome with | .expired => "expired" | .storage => "storage" | _ => "protocol"
    ⟨signInErrorPhase code,none,none,some code⟩

structure Surface where
  attemptId : String
  initPage : String
  expiresAt : String
  web : Bool
  locale : String
  nonce : String

def progress (x : Exchange) (token : String) (p : Surface) : List Progress :=
  [⟨signInWaiting,some p.initPage,some p.expiresAt,none⟩,⟨signInExchanging,none,none,none⟩] ++
    (if reachedCommit x token then [⟨signInCommitting,none,none,none⟩] else []) ++ [lastProgress (finish x token)]

def callback (x : Exchange) (outcome : Exit) (web : Bool) : Nat × Option String :=
  match outcome with
  | .confirmed => (302,x.page.map Page.returnURL)
  | .cancelled => (204,none)
  | _ => (if web then 200 else 204,none)

structure Public where
  phases : List String
  settled : String × String
  response : Nat × Option String
  headers : Array String
  body : String
  stateText : Option String
  deriving DecidableEq, Repr

/-- Observe the read after settlement separately from the observed commit.
    A concurrent store update or removal can affect this later read. -/
def publicView (x : Exchange) (token : String) (p : Surface) (read : AccountIdentity.Slot) : Public :=
  let changes := progress x token p
  let done_ := finish x token
  let view := AccountWatch.view read (some (loginView p.attemptId changes))
  let response := callback x done_ p.web
  ⟨"initializing" :: changes.map Progress.phase, (signInKey,settlement done_), response,
    signInBrowserHeaders response.1 (response.2.getD "") p.nonce,
    (if response.1 = 200 then signInFailureHtml p.locale (signInFailureMessage p.locale) p.nonce else ""),
    view.toOption.map (fun s => (AccountWire.state (AccountWire.loginOrder changes) s).text)⟩

theorem public_substitution (x : Exchange) (left right : String) (p : Surface) (a b : AccountIdentity.Slot)
    (sameClass : tokenOK left = tokenOK right) (readClass : storage a = storage b) :
    publicView x left p a = publicView x right p b := by
  have stage : reachedCommit x left = reachedCommit x right := by simp only [reachedCommit,sameClass]
  have out : finish x left = finish x right := by simp only [finish,sameClass]
  simp only [publicView,progress,stage,out,view,readClass]

/-- Both compared stores may contain their respective private tokens. The
    public read-class precondition follows from the existing record validator. -/
theorem stored_token_private (x : Exchange) (left right : String) (p : Surface)
    (fields : AccountRoute.Fields) (leftOK : tokenOK left = true) (rightOK : tokenOK right = true) :
    publicView x left p (.entry {fields with token := some left}) =
    publicView x right p (.entry {fields with token := some right}) := by
  apply public_substitution _ _ _ _ _ _ (leftOK.trans rightOK.symm)
  apply view_substitution
  simp [tokenOK] at leftOK rightOK
  have a : left.isEmpty = false := by simpa using leftOK.1
  have b : right.isEmpty = false := by simpa using rightOK.1
  exact a.trans b.symm

/-- Heap for the object literal passed by the account provider. Version one
    is the binary64 value 1.0. The other two fields are opaque strings. -/
def payloadHeap (origin token : String) : CredentialRecordFile.Heap 1 := fun _ =>
  ⟨.plain,[("version",.number 0x3ff0000000000000),("token",.text (signInRecordToken token)),
    ("issuer",.text (signInRecordIssuer origin))]⟩

def grantRecord : CredentialRecordFile.Stored 1 := .grant (.ref 0)

theorem local_grant_admitted (origin token : String) :
    RecordMutation.validate (payloadHeap origin token) signInKey grantRecord = none := by
  apply (RecordMutation.grant_pass ..).mpr
  apply CredentialRecordFile.Admitted.container
  · simp
  · simp [payloadHeap]
  · intro field mem
    simp [payloadHeap] at mem
    rcases mem with rfl | rfl | rfl
    · exact .number _ _ (by decide)
    · exact .text _ _
    · exact .text _ _

/-- Roundtrip for the stock account record when decoding the written YAML
    preserves the payload fields and the grant wrapper. -/
theorem cold_grant (origin token file : String) (dst : CredentialRecordFile.Heap m) (f : Fin 1 → Fin m)
    (copy : RecordMutation.Copies (payloadHeap origin token) dst f) (quote : CredentialRecordFile.Val m → String)
    (entry : CredentialRecordFile.Val m)
    (schema : CredentialRecordFile.mapping dst entry = some [("kind",.text recGrantTag),("payload",.ref (f 0))]) :
    CredentialRecordFile.parseOne dst quote file signInKey entry = .ok (.grant (.ref (f 0))) ∧
    (dst (f 0)).fields = [("version",.number 0x3ff0000000000000),("token",.text token),("issuer",.text origin)] := by
  exact ⟨RecordMutation.grant_cold_read _ _ _ copy quote file signInKey entry (.ref 0)
    (local_grant_admitted origin token) schema,copy.fields 0⟩

def localPlan (x : Exchange) (token : String) (current : Option (CredentialRecordFile.Stored 1)) :=
  RecordMutation.prepare (payloadHeap x.origin token) signInKey current (fun _ => .ok (some grantRecord))

theorem local_write_plan (x : Exchange) (token : String) (current : Option (CredentialRecordFile.Stored 1)) :
    localPlan x token current = .write current grantRecord := by
  simp [localPlan,RecordMutation.prepare,local_grant_admitted]

/-- The stock local provider after successful locked reconciliation, with a
    selected record-update watcher and no other writer before describeRecord. -/
def withLocalStore (x : Exchange) (token : String) (current : Option (CredentialRecordFile.Stored 1))
    (parent file : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :=
  let plan := localPlan x token current
  let evidence := RecordMutation.effects plan parent file ctx host
  let record := RecordMutation.after plan current parent file ctx host
  let store : Store := ⟨x.store.gate,evidence.acknowledgedWrite,
    (if evidence.notice.isSome then [signInKey] else []),some record.isSome,"protocol"⟩
  {x with store}

theorem local_confirmed_iff (x : Exchange) (token : String) (current : Option (CredentialRecordFile.Stored 1))
    (parent file : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :
    finish (withLocalStore x token current parent file ctx host) token = .confirmed ↔
    reachedCommit x token = true ∧ x.store.gate.canWrite = true ∧ ctx.afterOK = true ∧ ctx.unlockOK = true ∧
      ∃ text, ctx.rendered = some text ∧ (SecretFile.replace .record parent file text host).finish = .published := by
  rw [confirmed_iff]
  simp only [withLocalStore,local_write_plan,RecordMutation.after_write,RecordMutation.effects]
  change (reachedCommit x token = true ∧ _) ↔ _
  rw [SecretFile.acknowledged_iff]
  cases render : ctx.rendered with
  | none => simp [SecretFile.mutation,SecretFile.Edit.changes,sfSkipRecord]
  | some text =>
    cases ended : (SecretFile.replace .record parent file text host).finish <;>
      simp [SecretFile.mutation,SecretFile.Edit.changes,SecretFile.Edit.site,sfSkipRecord,ended]

def storedGrant (origin token : String) : AccountIdentity.Slot :=
  .entry ⟨signInRecordKind,some signInRecordVersion,some (signInRecordToken token),some (signInRecordIssuer origin)⟩

/-- Each run may publish different YAML and use different temporary names.
    Compare the frontend-visible results after the two actual local commits,
    with each subsequent read seeing the grant from its own run. -/
theorem local_confirmed_private (x : Exchange) (left right : String) (p : Surface)
    (lc rc : Option (CredentialRecordFile.Stored 1)) (parent file : String)
    (lt rt : SecretFile.Context) (lh rh : SecretFile.Host)
    (a : finish (withLocalStore x left lc parent file lt lh) left = .confirmed)
    (b : finish (withLocalStore x right rc parent file rt rh) right = .confirmed) :
    publicView (withLocalStore x left lc parent file lt lh) left p (storedGrant x.origin left) =
    publicView (withLocalStore x right rc parent file rt rh) right p (storedGrant x.origin right) := by
  have l := (confirmed_iff ..).mp a
  have r := (confirmed_iff ..).mp b
  have nonempty (store : Exchange) (token : String) (h : reachedCommit store token = true) :
      token.isEmpty = false := by
    simpa using (show token ≠ "" from (by simp [reachedCommit,tokenOK] at h; tauto))
  have views : storage (storedGrant x.origin left) = storage (storedGrant x.origin right) := by
    exact view_substitution ⟨signInRecordKind,some signInRecordVersion,none,some x.origin⟩ left right
      ((nonempty _ _ l.1).trans (nonempty _ _ r.1).symm)
  simp only [publicView,progress,l.1,r.1,a,b,view,views]
  rfl

def publishedAndReleased (parent file : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :=
  ctx.afterOK = true ∧ ctx.unlockOK = true ∧
    ∃ text, ctx.rendered = some text ∧ (SecretFile.replace .record parent file text host).finish = .published

/-- Derive equality of both public channels directly from two file replacements
    with possibly different private contents and from the gated stock flow. -/
theorem published_grants_private (x : Exchange) (left right : String) (p : Surface)
    (lc rc : Option (CredentialRecordFile.Stored 1)) (parent file : String)
    (lt rt : SecretFile.Context) (lh rh : SecretFile.Host) (allowed : reachedCommit x left = true)
    (valid : tokenOK left = tokenOK right) (owns : x.store.gate.canWrite = true)
    (leftDone : publishedAndReleased parent file lt lh) (rightDone : publishedAndReleased parent file rt rh) :
    publicView (withLocalStore x left lc parent file lt lh) left p (storedGrant x.origin left) =
    publicView (withLocalStore x right rc parent file rt rh) right p (storedGrant x.origin right) := by
  apply local_confirmed_private
  · exact (local_confirmed_iff ..).mpr ⟨allowed,owns,leftDone⟩
  · exact (local_confirmed_iff ..).mpr ⟨by simpa only [reachedCommit,valid] using allowed,owns,rightDone⟩

end HarnessSecurity.SignInExchange
