import EventFeed
import DownlinkWire
import «DownlinkProgram.types»

namespace HarnessSecurity.Downlink
open Lean

/-- One promise chain per RemoteStreamMuxConnection. A release denotes
settlement of its in-flight native send, by callback or rejection. The
closed-socket rejection is represented at its readiness check. -/
inductive Op (α : Type) | put (encoded : Option α) | start (socketOpen : Bool) | release
structure State (α : Type) where
  pending : List α
  busy : Bool
structure Attempt (α : Type) where
  packet : α
  socketOpen : Bool

def start (s : State α) (isOpen : Bool) : State α × List (Attempt α) :=
  if s.busy then (s,[]) else match s.pending with
  | [] => (s,[])
  | x::xs => (⟨xs,isOpen⟩,[⟨x,isOpen⟩])

def step (s : State α) : Op α → State α × List (Attempt α)
  | .put frame => (⟨s.pending ++ frame.toList,s.busy⟩,[])
  | .release => (⟨s.pending,false⟩,[])
  | .start ready => start s ready

def run (s : State α) : List (Op α) → State α × List (Attempt α)
  | [] => (s,[])
  | op::ops =>
    let (next,head) := step s op
    let (last,tail) := run next ops
    (last,head ++ tail)

def encoded : Op α → List α | .put frame => frame.toList | _ => []

private theorem step_fifo (s : State α) (op : Op α) :
    ((step s op).2.map Attempt.packet) ++ (step s op).1.pending = s.pending ++ encoded op := by
  rcases s with ⟨q,b⟩
  cases op <;> cases b <;> cases q <;> simp [step,start,encoded]

/-- Counts occurrences, not merely packet equality. All dequeued frames,
including ones suppressed because their socket closed, form the exact FIFO
prefix of the preexisting queue plus successfully serialized inputs. -/
theorem fifo (s : State α) (ops : List (Op α)) :
    ((run s ops).2.map Attempt.packet) ++ (run s ops).1.pending = s.pending ++ ops.flatMap encoded := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons head tail ih =>
    simp only [run,List.map_append,List.append_assoc,ih,List.flatMap_cons]
    rw [← List.append_assoc,step_fifo,List.append_assoc]

def writes (s : State α) (ops : List (Op α)) : List α :=
  ((run s ops).2.filter Attempt.socketOpen).map Attempt.packet

theorem written_in_order (s : State α) (ops : List (Op α)) :
    (writes s ops).Sublist (s.pending ++ ops.flatMap encoded) := by
  rw [← fifo]
  exact ((List.filter_sublist ..).map Attempt.packet).trans (List.sublist_append_left ..)

def forConnection (k : Nat) : List (Nat × Op α) → List (Op α)
  | [] => []
  | (n,op)::tail => if n = k then op :: forConnection k tail else forConnection k tail

/-- Execute a joint schedule against separate socket objects. Returned writes
record the physical destination observed at the native WebSocket.send call. -/
def network (states : Nat → State α) : List (Nat × Op α) → List (Nat × α)
  | [] => []
  | (n,op)::tail =>
    let (next,attempts) := step (states n) op
    let outgoing := (attempts.filter Attempt.socketOpen).map fun a => (n,a.packet)
    outgoing ++ network (fun k => if k = n then next else states k) tail

def addressed (k : Nat) (xs : List (Nat × α)) := xs.filterMap fun (n,v) => if n = k then some v else none

theorem socket_projection (states : Nat → State α) (ops : List (Nat × Op α)) (k : Nat) :
    addressed k (network states ops) = writes (states k) (forConnection k ops) := by
  induction ops generalizing states with
  | nil => simp [network,addressed,writes,run,forConnection]
  | cons head tail ih =>
    rcases head with ⟨n,op⟩
    simp only [network,addressed,List.filterMap_append]
    change _ ++ addressed k (network _ tail) = _
    rw [ih]
    by_cases h : n = k
    · subst n
      simp [forConnection,writes,run,List.filterMap_map]
    · simp [forConnection,h,Ne.symm h,List.filterMap_map]

inductive FeedOp | broadcast (n : EventFeed.Notification) (access : EventFeed.Access)
    (queueClosed ended cancelled previousWriteFailed : Bool)
  | start (isOpen : Bool) | release

/-- A single subscribed stream, after ready, with an empty event inbox at the
sampled publications. The transport queue may retain any number of its frames.
The scope excludes termination frames and other kinds of generator output. -/
def notificationOp (c : EventFeed.Client) (streamId : String) : FeedOp → Op Json
  | .broadcast n a closed ended aborted failed =>
    .put (if failed then none else match EventFeed.readPublication c a n closed ended aborted with
      | .item j => some (DownlinkWire.item streamId (some j))
      | _ => none)
  | .start ready => .start ready
  | .release => .release

theorem member_socket_write (c : EventFeed.Client) (streamId : String) (role : EventFeed.Peer → String)
    (bound : Option EventFeed.Peer) (live : EventFeed.Peer → Bool) (interactions : EventFeed.Peer → String)
    (payload : Json) (registered : Bool) (used draws : List String) (ops : List FeedOp) (packet : Json)
    (registeredClient : EventFeed.subscribe bound live interactions role payload registered used draws = some c)
    (member : role c.peer ≠ "owner")
    (unchanged : ∀ n a cl en ab f, FeedOp.broadcast n a cl en ab f ∈ ops → a.kindNow = role c.peer)
    (sent : packet ∈ writes ⟨[],false⟩ (ops.map (notificationOp c streamId))) :
    bound = some c.peer ∧ ∃ n a cl en, FeedOp.broadcast n a cl en false false ∈ ops ∧ cl = false ∧
      packet = DownlinkWire.item streamId (some (EventFeed.wire n)) ∧
      ∃ rs, Resolution.notificationResources n.readers = some rs ∧ a.available = true ∧
      ∀ i r, rs[i]? = some r → Remote.permittedAt a.permissions ("event:" ++ n.name) i r := by
  have source := (written_in_order _ _).subset sent
  simp only [List.nil_append,List.mem_flatMap,List.mem_map] at source
  obtain ⟨op,⟨entry,atEntry,rfl⟩,h⟩ := source
  cases entry with
  | start ready => simp [notificationOp,encoded] at h
  | release => simp [notificationOp,encoded] at h
  | broadcast n a cl en ab f =>
    cases f with
    | true => simp [notificationOp,encoded] at h
    | false =>
      cases hr : EventFeed.readPublication c a n cl en ab with
      | wait => simp [notificationOp,encoded,hr] at h
      | stop => simp [notificationOp,encoded,hr] at h
      | item value =>
        obtain ⟨b,ha,hc,hv,perms⟩ := EventFeed.member_read_requires_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          registeredClient member (unchanged _ _ _ _ _ _ atEntry) hr
        subst ab
        exact ⟨b,n,a,cl,en,atEntry,hc,by simpa [notificationOp,encoded,hr,hv] using h,perms⟩

/-- Only successful item deliveries are observed. The raw representation is
parsed JSON. Malformed frames have separate carrier failure effects. -/
def parseItem (j : Json) : Option (String × Option Json) := do
  let obj ← j.getObj?.toOption
  let kind ← (j.getObjVal? "type").toOption
  let id ← (j.getObjVal? "streamId").toOption
  let id ← id.getStr?.toOption
  let v := (j.getObjVal? "value").toOption
  if kind.getStr?.toOption == some DownlinkWire.clientItemTag && !id.isEmpty && obj.size == (if v.isSome then 3 else 2)
  then some (id,v) else none
theorem round_trip (id : String) (nonempty : id.isEmpty = false) (v : Option Json) :
    parseItem (DownlinkWire.item id v) = some (id,v) := by
  cases v with
  | none =>
    change (if _ && !id.isEmpty && _ then some (id,none) else none) = _
    simp [nonempty]
    constructor <;> rfl
  | some j =>
    change (if _ && !id.isEmpty && _ then some (id,some j) else none) = _
    simp [nonempty]
    constructor <;> rfl

structure ClientRead where
  current : Option Nat
  registered : String → Option Nat
  inboxAccepts : Nat → Bool
  abortedAtYield : Nat → Bool

/-- A text delivery followed by the next read of its frame, preserving its
place in the FIFO. Numbers denote particular socket and iterator instances. -/
def clientValue (reader : ClientRead) (socket : Nat) (j : Json) : Option (Nat × Option Json) := do
  if reader.current != some socket then none else
    let (id,v) ← parseItem j
    let slot ← reader.registered id
    if reader.inboxAccepts slot && !reader.abortedAtYield slot then some (slot,v) else none

/-- Normalize only the item observable of the extracted receive stages.
Terminal and carrier failure have distinct source effects and neither yields
an item at this observation. -/
def clientValueFromAst (r : ClientRead) (socket : Nat) (j : Json) : Option (Nat × Option Json) := do
  let (id,value) ← parseItem j
  let slot := r.registered id
  if Pure.downlinkStage (r.current == some socket) true true slot.isSome DownlinkWire.clientItemTag != "item"
  then none else
    let selected ← slot
    if r.inboxAccepts selected && !r.abortedAtYield selected then some (selected,value) else none

theorem client_projection (r : ClientRead) (socket : Nat) (j : Json) :
    clientValueFromAst r socket j = clientValue r socket j := by
  by_cases h : r.current = some socket
  · cases frame : parseItem j with
    | none => simp [clientValueFromAst,clientValue,frame,h]
    | some pair =>
      rcases pair with ⟨id,v⟩
      cases reg : r.registered id <;> simp [clientValueFromAst,clientValue,h,frame,reg,Pure.downlinkStage,DownlinkWire.clientItemTag]
  · cases frame : parseItem j with
    | none => simp [clientValueFromAst,clientValue,frame,h]
    | some pair =>
      rcases pair with ⟨id,v⟩
      simp [clientValueFromAst,clientValue,h,frame,Pure.downlinkStage]

theorem client_route (r : ClientRead) (socket slot : Nat) (j : Json) (w : Option Json)
    (seen : clientValue r socket j = some (slot,w)) :
    ∃ id, parseItem j = some (id,w) ∧ r.registered id = some slot := by
  by_cases wrong : r.current != some socket
  · simp [clientValue,wrong] at seen
  · cases h : parseItem j with
    | none => simp [clientValue,wrong,h] at seen
    | some pair =>
      rcases pair with ⟨id,v⟩
      cases reg : r.registered id with
      | none => simp [clientValue,wrong,h,reg] at seen
      | some which =>
        simp [clientValue,wrong,h,reg] at seen
        grind

theorem routed_item_iff (r : ClientRead) (socket slot : Nat) (id : String) (v w : Option Json)
    (valid : id.isEmpty = false) :
    clientValue r socket (DownlinkWire.item id v) = some (slot,w) ↔
    r.current = some socket ∧ r.registered id = some slot ∧ r.inboxAccepts slot = true ∧
      r.abortedAtYield slot = false ∧ w = v := by
  cases h : r.registered id <;> simp [clientValue,round_trip id valid,h]
  grind

theorem member_client_value (c : EventFeed.Client) (id : String) (role : EventFeed.Peer → String)
    (bound : Option EventFeed.Peer) (live : EventFeed.Peer → Bool) (interactions : EventFeed.Peer → String)
    (payload : Json) (registered : Bool) (used draws : List String) (ops : List FeedOp) (packet : Json)
    (r : ClientRead) (socket slot : Nat) (v : Option Json) (valid : id.isEmpty = false)
    (client : EventFeed.subscribe bound live interactions role payload registered used draws = some c)
    (member : role c.peer ≠ "owner")
    (unchanged : ∀ n a cl en ab f, FeedOp.broadcast n a cl en ab f ∈ ops → a.kindNow = role c.peer)
    (sent : packet ∈ writes ⟨[],false⟩ (ops.map (notificationOp c id)))
    (seen : clientValue r socket packet = some (slot,v)) :
    bound = some c.peer ∧ r.current = some socket ∧ r.registered id = some slot ∧
    ∃ n a en, FeedOp.broadcast n a false en false false ∈ ops ∧ v = some (EventFeed.wire n) ∧
      ∃ rs, Resolution.notificationResources n.readers = some rs ∧ a.available = true ∧
        ∀ i resource, rs[i]? = some resource → Remote.permittedAt a.permissions ("event:" ++ n.name) i resource := by
  obtain ⟨identity,n,a,cl,en,atEntry,rfl,rfl,grants⟩ :=
    member_socket_write c id role bound live interactions payload registered used draws ops packet client member unchanged sent
  obtain ⟨physical,logical,_,_,value⟩ := (routed_item_iff r socket slot id _ v valid).mp seen
  exact ⟨identity,physical,logical,n,a,en,atEntry,value,grants⟩

end HarnessSecurity.Downlink
