import HttpRouting
import «RawUploadProgram.types»

namespace HarnessSecurity.RawUpload
open Pure HttpRouting

structure Agent where
  id : String
  ref : Nat
  session : Nat
  origin : String
  deriving DecidableEq

structure Query where
  sessionId : Option String
  name : Option String
  mediaType : Option String

structure Body where
  ref : Nat
  signal : Nat
  -- Finite successful reads of fixed-size byte views. Failure before EOF
  -- and cancellation at the actual checks are separate observations.
  chunks : List (List UInt8)
  cancelledDuringRead : Bool
  eof : Bool
  cancelledBeforeSave : Bool

structure Host where
  live : String → Option Agent
  resume : String → Option Agent
  accepted : List String
  imageLimit : Nat
  messageLimit : Nat

inductive Payload where
  | file (body signal : Nat) (name : Option String)
  | image (bytes : List UInt8) (media : String) (name : Option String)
  deriving DecidableEq

structure Write where
  agent : Agent
  payload : Payload
  deriving DecidableEq

def fits (limit total : Nat) : List (List UInt8) → Bool
  | [] => true
  | bs::rest => !ruTooLarge (total+bs.length : Nat) limit && fits limit (total+bs.length) rest

theorem fits_iff (limit total : Nat) (chunks : List (List UInt8)) (prior : total ≤ limit) :
    fits limit total chunks = true ↔ total + chunks.flatten.length ≤ limit := by
  induction chunks generalizing total with
  | nil => simp [fits,prior]
  | cons bs rest ih =>
    by_cases ok : total+bs.length ≤ limit
    · have h : ruTooLarge ((total : Int) + (bs.length : Int)) limit = false := by simp [ruTooLarge]; omega
      simp [fits,h,ih _ ok,Nat.add_assoc]
    · have h : ruTooLarge ((total : Int) + (bs.length : Int)) limit = true := by simp [ruTooLarge]; omega
      simp [fits,h]; omega

def selected (h : Host) (sid : String) := (h.live sid).orElse (fun _ => h.resume sid)

def intent (r : Request) (q : Query) (b : Body) (h : Host) : Option Write := do
  guard (!ruWrongVerb r.verb && !ruWrongMedia r.media)
  guard (!ruNoSession q.sessionId.isNone (q.sessionId.getD ""))
  let sid ← q.sessionId
  let a ← selected h sid
  guard (!ruSubagent a.origin)
  match q.mediaType with
  | none => return ⟨a,.file b.ref b.signal q.name⟩
  | some mt =>
    guard (h.accepted.contains mt && !b.cancelledDuringRead && b.eof &&
      fits (min h.imageLimit h.messageLimit) 0 b.chunks && !b.cancelledBeforeSave)
    return ⟨a,.image b.chunks.flatten mt q.name⟩

def routed (web : Option (Option Peer)) (c : Carrier) (t : Tables) (r : Request)
    (routeId : Nat) (q : Query) (b : Body) (h : Host) : Option Write := do
  match ← dispatch web c t r with
  | .exact id => if id = routeId && r.path = ruPath then intent r q b h else none
  | _ => none

theorem authorized_storage (web : Option (Option Peer)) (c : Carrier) (t : Tables) (r : Request)
    (id : Nat) (q : Query) (b : Body) (h : Host) (w : Write) :
    routed web c t r id q b h = some w ↔
      (∃ p, web = some (some p) ∧ carrierOK c = true ∧ t.exact r.path r.verb = some id ∧ t.role p = "owner") ∧
      r.path = ruPath ∧ intent r q b h = some w := by
  rw [← dispatch_exact]
  cases hd : dispatch web c t r with
  | none => simp [routed,hd]
  | some target =>
    cases target with
    | exact row =>
      by_cases eq : row = id <;> by_cases path : r.path = ruPath <;> simp [routed,hd,eq,path]
    | ordinary | reply => simp [routed,hd]

def eligible (r : Request) (q : Query) (h : Host) (a : Agent) : Prop :=
  r.verb = "POST" ∧ r.media = "application/octet-stream" ∧ ∃ sid, q.sessionId = some sid ∧ sid ≠ "" ∧
    selected h sid = some a ∧ a.origin ≠ "subagent"

theorem file_iff (r : Request) (q : Query) (b : Body) (h : Host) (a : Agent)
    (ref sig : Nat) (name : Option String) :
    intent r q b h = some ⟨a,.file ref sig name⟩ ↔ eligible r q h a ∧ q.mediaType = none ∧
      ref = b.ref ∧ sig = b.signal ∧ name = q.name := by
  cases sid : q.sessionId with
  | none => simp [intent,eligible,sid,ruNoSession,guard]
  | some k =>
    cases hm : q.mediaType <;>
      simp [intent,eligible,sid,hm,ruWrongVerb,ruWrongMedia,ruNoSession,ruSubagent,Option.bind_eq_some_iff,guard]
    grind

theorem image_iff (r : Request) (q : Query) (b : Body) (h : Host) (a : Agent)
    (bytes : List UInt8) (mt : String) (name : Option String) :
    intent r q b h = some ⟨a,.image bytes mt name⟩ ↔ eligible r q h a ∧ q.mediaType = some mt ∧
      mt ∈ h.accepted ∧ b.cancelledDuringRead = false ∧ b.eof = true ∧
      b.chunks.flatten.length ≤ h.imageLimit ∧ b.chunks.flatten.length ≤ h.messageLimit ∧
      b.cancelledBeforeSave = false ∧ bytes = b.chunks.flatten ∧ name = q.name := by
  have bound : fits (min h.imageLimit h.messageLimit) 0 b.chunks = true ↔
      b.chunks.flatten.length ≤ h.imageLimit ∧ b.chunks.flatten.length ≤ h.messageLimit := by
    simpa using fits_iff (min h.imageLimit h.messageLimit) 0 b.chunks (Nat.zero_le _)
  cases sid : q.sessionId with
  | none => simp [intent,eligible,sid,ruNoSession,guard]
  | some k =>
    cases hm : q.mediaType <;>
      simp [intent,eligible,sid,hm,ruWrongVerb,ruWrongMedia,ruNoSession,ruSubagent,Option.bind_eq_some_iff,guard,bound]
    grind

structure Receipt where
  session : Nat
  id : String
  saved : Nat
  imageBytes : Option Nat
  deriving DecidableEq

/-- The storage backend and the UUID service supply their outcomes. current
    samples the live Agent at stage(), after the awaited save. -/
def stage (w : Write) (saved : Option Nat) (cancelAfter : Bool) (current : String → Option Nat) (uuid : String) :
    Option Receipt := do
  let val ← saved
  let size ← match w.payload with
    | .file .. => some none
    | .image bs .. => if cancelAfter then none else some (some bs.length)
  guard (current w.agent.id == some w.agent.ref)
  return ⟨w.agent.session,uuid,val,size⟩

theorem receipt_owner (w : Write) (saved : Option Nat) (after : Bool) (current : String → Option Nat)
    (uuid : String) (out : Receipt) (ok : stage w saved after current uuid = some out) :
    saved = some out.saved ∧ current w.agent.id = some w.agent.ref ∧
    out.session = w.agent.session ∧ out.id = uuid := by
  cases hp : w.payload <;> cases after <;>
    simp [stage,hp,Option.bind_eq_some_iff,guard] at ok <;> grind

theorem image_cancel_after_save (a : Agent) (bs : List UInt8) (mt : String) (name : Option String)
    (saved : Nat) (current : String → Option Nat) (id : String) :
    stage ⟨a,.image bs mt name⟩ (some saved) true current id = none := rfl

abbrev Ledger := Nat → String → Option Receipt

def publish (s : Ledger) (r : Receipt) : Ledger := fun session id =>
  if session = r.session ∧ id = r.id then some r else s session id

theorem separate_sessions (s : Ledger) (r : Receipt) (other : Nat) (id : String) (different : other ≠ r.session) :
    publish s r other id = s other id := by simp [publish,different]

theorem session_history (s : Ledger) (writes : List Receipt) (owner : Nat) :
    (writes.foldl publish s) owner = ((writes.filter (fun r => r.session == owner)).foldl publish s) owner := by
  have aux (xs : List Receipt) (x y : Ledger) (agree : x owner = y owner) :
      (xs.foldl publish x) owner = ((xs.filter (fun r => r.session == owner)).foldl publish y) owner := by
    induction xs generalizing x y with
    | nil => exact agree
    | cons r rest ih =>
      by_cases same : r.session = owner
      · simp only [List.foldl_cons,List.filter_cons,beq_iff_eq.mpr same,ite_true]
        apply ih
        funext k; simp [publish,agree]
      · simp [same]
        apply ih
        funext k; simp [publish,Ne.symm same,agree]
  exact aux writes s s rfl

def issue (web : Option (Option Peer)) (c : Carrier) (t : Tables) (r : Request) (routeId : Nat)
    (q : Query) (b : Body) (h : Host) (saved : Option Nat) (cancelAfter : Bool)
    (current : String → Option Nat) (uuid : String) :=
  (routed web c t r routeId q b h).bind (fun w => stage w saved cancelAfter current uuid)

theorem issued_from_owner_to_session (web : Option (Option Peer)) (c : Carrier) (t : Tables)
    (r : Request) (id : Nat) (q : Query) (b : Body) (h : Host) (saved : Option Nat) (after : Bool)
    (current : String → Option Nat) (uuid : String) (out : Receipt)
    (issued : issue web c t r id q b h saved after current uuid = some out) :
    ∃ p w, web = some (some p) ∧ t.role p = "owner" ∧ carrierOK c = true ∧
      t.exact r.path r.verb = some id ∧ r.path = ruPath ∧ intent r q b h = some w ∧
      eligible r q h w.agent ∧ saved = some out.saved ∧ current w.agent.id = some w.agent.ref ∧
      out.session = w.agent.session ∧ out.id = uuid := by
  obtain ⟨w,hw,hs⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨⟨p,peer,carrier,route,role⟩,path,good⟩ := (authorized_storage ..).1 hw
  have elig : eligible r q h w.agent := by
    cases w with
    | mk a payload => cases payload with
      | file ref sig name => exact ((file_iff ..).1 good).1
      | image bytes mt name => exact ((image_iff ..).1 good).1
  exact ⟨p,w,peer,role,carrier,route,path,good,elig,receipt_owner _ _ _ _ _ _ hs⟩

theorem published_lookup (s : Ledger) (out : Receipt) :
    publish s out out.session out.id = some out := by simp [publish]

theorem default_upload_identity (existsRoute aborted destroyed trusted before after : Bool)
    (initial post : HostAdmission.Lifetime) (browserRead apiRead : HostAdmission.CookieRead) (browser : Peer)
    (ops : String → Option Peer) (peerDead hostDead : Peer → Bool) (c : Carrier) (t : Tables)
    (r : Request) (id : Nat) (q : Query) (b : Body) (h : Host) (w : Write) :
    let fs := [HostAdmission.tokenFrame (HostAdmission.cookiesSelect browserRead apiRead browser ops) before after post peerDead]
    let web := HostAdmission.delivery existsRoute aborted destroyed (HostAdmission.authorize "required" trusted initial fs hostDead)
    routed web c t r id q b h = some w →
    ∃ p, t.role p = "owner" ∧ trusted = true ∧ hostDead p = false ∧ peerDead p = false ∧
      (((∃ cred, HostAdmission.valid browserRead cred ∧ cred.credential = .browser) ∧ p = browser) ∨
       ((¬ ∃ cred, HostAdmission.valid browserRead cred ∧ cred.credential = .browser) ∧
          ∃ cred key, HostAdmission.valid apiRead cred ∧ cred.credential = .api key ∧ ops key = some p)) := by
  intro fs web write
  obtain ⟨⟨p,delivered,_,_,owner⟩,_,_⟩ := (authorized_storage ..).1 write
  obtain ⟨_,_,_,trust,_,_,_,_,peer,host,identity⟩ := (HostAdmission.default_http_credential ..).1 delivered
  exact ⟨p,owner,trust,host,peer,identity⟩

end HarnessSecurity.RawUpload
