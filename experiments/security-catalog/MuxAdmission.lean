import HttpRouting
import MuxBinding
import «MuxProgram.types»

namespace HarnessSecurity.MuxAdmission
open Lean Pure
abbrev Peer := HostAdmission.Peer

/-- Registry and socket observations at the default token upgrade middleware.
The final destroyed check in the web host is sampled separately. -/
structure Upgrade where
  sameOperator : Bool
  apiNamesPeer : Bool
  pluginActive : Bool
  peerAborted : Bool
  occupied : Bool
  destroyedAfterInstall : Bool
  hostSocketLive : Bool
  handshakeAccepted : Bool
  scopeBound : Bool

def continues (u : Upgrade) := muxContinues u.sameOperator u.apiNamesPeer u.pluginActive
  u.peerAborted u.occupied u.destroyedAfterInstall

def connected (answer : Option (Option Peer)) (u : Upgrade) : Option Peer := do
  let some p ← answer | none
  if continues u && u.hostSocketLive && u.handshakeAccepted && u.scopeBound then some p else none

theorem middleware_iff (u : Upgrade) : continues u = true ↔
    (u.sameOperator = false ∧ u.apiNamesPeer = false) ∨
    (u.sameOperator = true ∧ u.pluginActive = true ∧ u.peerAborted = false ∧
      u.occupied = false ∧ u.destroyedAfterInstall = false) := by
  cases h : u.sameOperator <;> simp [continues,muxContinues,muxOperatorStops,h]
  grind

theorem connected_iff (answer : Option (Option Peer)) (u : Upgrade) (p : Peer) :
    connected answer u = some p ↔ answer = some (some p) ∧ continues u = true ∧
    u.hostSocketLive = true ∧ u.handshakeAccepted = true ∧ u.scopeBound = true := by
  cases answer with
  | none => simp [connected]
  | some peer => cases peer <;> simp [connected]
                 grind

theorem required_identity (existsRoute aborted destroyed trusted : Bool) (initial : HostAdmission.Lifetime)
    (frames : List HostAdmission.Frame) (dead : Peer → Bool) (u : Upgrade) (p : Peer) :
    connected (HostAdmission.delivery existsRoute aborted destroyed
      (HostAdmission.authorize "required" trusted initial frames dead)) u = some p ↔
    (existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ trusted = true ∧
      HostAdmission.stopped initial = false ∧ dead p = false ∧ ∃ prior f later,
      frames = prior ++ f :: later ∧ (∀ x ∈ prior, HostAdmission.decision x = none) ∧ HostAdmission.verified f p) ∧
    continues u = true ∧ u.hostSocketLive = true ∧ u.handshakeAccepted = true ∧ u.scopeBound = true := by
  rw [connected_iff,HostAdmission.responder_identity]

theorem default_credential (existsRoute aborted destroyed trusted before after : Bool)
    (initial post : HostAdmission.Lifetime) (b a : HostAdmission.CookieRead) (browser p : Peer)
    (ops : String → Option Peer) (peerDead hostDead : Peer → Bool) (u : Upgrade) :
    let frames := [HostAdmission.tokenFrame (HostAdmission.cookiesSelect b a browser ops) before after post peerDead]
    connected (HostAdmission.delivery existsRoute aborted destroyed
      (HostAdmission.authorize "required" trusted initial frames hostDead)) u = some p ↔
    (existsRoute = true ∧ aborted = false ∧ destroyed = false ∧ trusted = true ∧
      HostAdmission.stopped initial = false ∧ before = true ∧ HostAdmission.stopped post = false ∧
      after = true ∧ peerDead p = false ∧ hostDead p = false ∧
      (((∃ c, HostAdmission.valid b c ∧ c.credential = .browser) ∧ p = browser) ∨
       ((¬ ∃ c, HostAdmission.valid b c ∧ c.credential = .browser) ∧
        ∃ c id, HostAdmission.valid a c ∧ c.credential = .api id ∧ ops id = some p))) ∧
    continues u = true ∧ u.hostSocketLive = true ∧ u.handshakeAccepted = true ∧ u.scopeBound = true := by
  simp only [connected_iff,HostAdmission.default_http_credential]

/-- Ordinary stream request passed to the gateway. The dedicated events
handler is outside this observation. Peer liveness is sampled again on open. -/
def request (live : Peer → Bool) (peer : Peer) (ep : String) (payload : Json) :
    Option (Peer × String × Json) :=
  MuxBinding.bind peer (fun name data (_ : Unit) p (_ _ : Unit) =>
    if name = MuxBinding.events ∨ live p = false ∨ HttpRouting.ordinaryName name = false
    then none else (HttpRouting.arguments data).map (fun a => (p,name,a))) ep payload () () ()

theorem ordinary_request_iff (live : Peer → Bool) (p q : Peer) (ep name : String) (data a : Json) :
    request live p ep data = some (q,name,a) ↔ p = q ∧ ep = name ∧ ep ≠ MuxBinding.events ∧
    live p = true ∧ HttpRouting.ordinaryName ep = true ∧ HttpRouting.arguments data = some a := by
  simp [request,MuxBinding.bind]
  grind

def receiver (bound : Option Peer) (t : HttpRouting.Tables) (x : HttpRouting.Access) (ep : String) (data : Json) :=
  (bound.bind fun p => request t.live p ep data).any fun (p,k,a) => HttpRouting.passes x t p k a

theorem receiver_iff (answer : Option (Option Peer)) (u : Upgrade) (t : HttpRouting.Tables)
    (x : HttpRouting.Access) (ep : String) (data : Json) :
    receiver (connected answer u) t x ep data = true ↔
    ∃ p raw d, connected answer u = some p ∧ ep ≠ MuxBinding.events ∧ t.live p = true ∧
      HttpRouting.ordinaryName ep = true ∧ HttpRouting.arguments data = some raw ∧
      x.liveAtPrepare p = true ∧ x.checkArgs ep raw = some d ∧
      (t.role p = "owner" ∨ ∃ rs, Remote.callResources d.groups = some rs ∧
        (d.action = "remoteAccess/follow" ∨ (x.available p d = true ∧
        ∀ i r, rs[i]? = some r → Remote.permittedAt (x.bindings p d) d.action i r))) := by
  cases hb : connected answer u with
  | none => simp [receiver]
  | some p =>
    simp [receiver]
    cases hr : request t.live p ep data with
    | none =>
      simp
      intro he hl hn a ha
      have impossible := (ordinary_request_iff t.live p p ep ep data a).mpr ⟨rfl,rfl,he,hl,hn,ha⟩
      simp [hr] at impossible
    | some row =>
      rcases row with ⟨q,k,a⟩
      obtain ⟨rfl,rfl,he,hl,hn,ha⟩ := (ordinary_request_iff ..).mp hr
      simp [he,hl,hn,ha,HttpRouting.passes]
      cases x.checkArgs ep a <;> simp [Remote.gateway_iff]

/-- Membership of logical stream IDs at the receive/settlement boundary. A
cancel or end delivers to the stream. Its pump removes the entry on settlement.
Duplicate opens raise before insertion. Socket shutdown is outside this trace. -/
inductive Action | openStream | item | finish | cancel | settled deriving DecidableEq, Repr
structure Frame where
  id : String
  act : Action
  deriving DecidableEq, Repr

def advance (ids : List String) (frame : Frame) : List String :=
  match frame.act with
  | .openStream => if ids.contains frame.id then ids else frame.id :: ids
  | .settled => ids.erase frame.id
  | _ => ids

def delivered (ids : List String) (f : Frame) :=
  match f.act with
  | .openStream => !ids.contains f.id
  | .settled => false
  | _ => ids.contains f.id

abbrev Network := Nat → List String
def update (s : Network) (e : Nat × Frame) : Network := fun socket =>
  if socket = e.1 then advance (s socket) e.2 else s socket

def atSocket (socket : Nat) (events : List (Nat × Frame)) :=
  events.filterMap fun (target,f) => if socket = target then some f else none

theorem local_history (s : Network) (es : List (Nat × Frame)) (k : Nat) :
    es.foldl update s k = (atSocket k es).foldl advance (s k) := by
  induction es generalizing s with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨target,f⟩
    rw [List.foldl_cons,ih]
    by_cases h : k = target <;> simp [atSocket,update,h]

theorem delivery_isolated (s t : Network) (xs ys : List (Nat × Frame)) (k : Nat) (f : Frame)
    (initial : s k = t k) (same : atSocket k xs = atSocket k ys) :
    delivered (xs.foldl update s k) f = delivered (ys.foldl update t k) f := by
  rw [local_history,local_history,same,initial]

/-- Absent value is the protocol's top-level undefined, distinct from JSON null.
Observe the arguments handed to inbox.push, before any inbox capacity check. -/
structure Input where
  frame : Frame
  value : Option Json

def itemAt (ids : List String) (e : Input) : List (String × Option Json) :=
  if e.frame.act == .item && ids.contains e.frame.id then [(e.frame.id,e.value)] else []

def received (k : Nat) (s : Network) : List (Nat × Input) → List (String × Option Json)
  | [] => []
  | (n,e) :: tail =>
    (if n = k then itemAt (s n) e else []) ++ received k (update s (n,e.frame)) tail

def localItems (ids : List String) : List Input → List (String × Option Json)
  | [] => []
  | e :: tail => itemAt ids e ++ localItems (advance ids e.frame) tail

def inputsAt (k : Nat) (es : List (Nat × Input)) :=
  es.filterMap fun (n,e) => if n = k then some e else none

theorem received_projection (k : Nat) (s : Network) (xs : List (Nat × Input)) :
    received k s xs = localItems (s k) (inputsAt k xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨n,e⟩
    simp only [received,ih]
    by_cases h : n = k
    · subst n
      simp [inputsAt,localItems,update]
    · simp [inputsAt,update,h,Ne.symm h]

theorem inbox_values_isolated (k : Nat) (s t : Network) (xs ys : List (Nat × Input))
    (initial : s k = t k) (same : inputsAt k xs = inputsAt k ys) :
    received k s xs = received k t ys := by
  rw [received_projection,received_projection,initial,same]

end HarnessSecurity.MuxAdmission
