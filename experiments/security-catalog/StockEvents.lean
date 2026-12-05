import StockEventData
import Refusal
import NotificationTrace

namespace HarnessSecurity.StockEvents
open Lean EventFeed StockEventData

/-- Plain lossless JSON arguments at the Host listener. A missing receiver or
    null throws on property access; a missing field returns JS undefined. -/
def first (args : Array Json) : Resolution.ReadResult :=
  ((args[0]?).map Resolution.ReadResult.value).getD .absent

def field (args : Array Json) (key : String) : Resolution.ReadResult :=
  match (args[0]? : Option Json) with
  | none | some Json.null => .threw
  | some v => ((v.getObjVal? key).toOption.map Resolution.ReadResult.value).getD .absent

def readers (mode : Mode) (args : Array Json) : Option (List (String × Resolution.ReadResult)) :=
  match mode with
  | .waterfall => none
  | .global => some []
  | .first kind => some [(kind,first args)]
  | .field kind k => some [(kind,field args k)]

def bind (name : String) (args : Array Json) : Option Notification := do
  let m ← catalog.lookup name
  return ⟨name,args,← readers m args⟩

theorem fixed_catalog :
    (catalog.map Prod.fst).Nodup ∧ catalog.length = 31 ∧
    (catalog.filter (fun e => decide (e.2 = Mode.global))).length = 24 ∧
    (catalog.filter (fun e => decide (e.2 = Mode.waterfall))).map Prod.fst =
      ["approval/request","user-questions/request"] ∧
    (catalog.filter (fun e => decide (e.2 = Mode.first "session"))).map Prod.fst =
      ["api-session/activity","api-session/error","api-session/removed","api-session/status"] ∧
    (catalog.filter (fun e => decide (e.2 = Mode.field "session" "sessionId"))).map Prod.fst =
      ["api-session/added"] := by decide

/-- The policy view and queue state observed at this visit to the registered
    client. The owner answer flag was captured at subscription time. -/
structure Visit where
  client : Client
  access : Access
  closed : Bool

def push (v : Visit) (n : Notification) :=
  if v.closed then none else publication v.client v.access n

def fanout (name : String) (args : Array Json) (visits : List Visit) : List (Option Json) :=
  let resolved := bind name args
  visits.map fun v => resolved.bind (push v)

theorem recipient_iff (name : String) (args : Array Json) (visits : List Visit)
    (i : Nat) (v : Visit) (atVisit : visits[i]? = some v) (packet : Json) :
    (fanout name args visits)[i]? = some (some packet) ↔
    ∃ m rs, catalog.lookup name = some m ∧ readers m args = some rs ∧ v.closed = false ∧
      packet = wire ⟨name,args,rs⟩ ∧ (v.client.answers = true ∨
        ∃ targets, Resolution.notificationResources rs = some targets ∧
          (v.access.kindNow = "owner" ∨ (v.access.available = true ∧ ∀ j r, targets[j]? = some r →
            Remote.permittedAt v.access.permissions ("event:" ++ name) j r))) := by
  cases h : v.closed <;>
    simp [fanout,List.getElem?_map,atVisit,push,h,bind,Option.bind_eq_some_iff,publication_iff]
  grind

def visitAs (client : Client) (closed : Bool) (kind : String) (p : Refusal.Policy) : Visit :=
  ⟨client,⟨kind,Refusal.available p,Refusal.snapshot p⟩,closed⟩

/-- Emission invokes decide with the event action on this recipient's
    principal, with no RPC args in the policy request. -/
theorem policy_agrees (client : Client) (closed : Bool) (kind name : String)
    (p : Refusal.Policy) (rs : List Remote.Resource) :
    permitted (visitAs client closed kind p).access name rs =
      (kind == "owner" || (Refusal.policyResult ("event:" ++ name) rs p).isNone) := by
  cases p <;> simp [visitAs,permitted,Pure.feedAction,Refusal.available,Refusal.policyResult,Refusal.checks_agree]

/-- Each position uses the policy observed for that subscriber. The ordered
    sequence of visited clients is a host input, allowing changes between visits. -/
def broadcast (name : String) (args : Array Json) (slots : List (Client × Bool))
    (policy : Nat → Peer → String × Refusal.Policy) :=
  fanout name args (slots.zipIdx.map fun ((cl,closed),i) =>
    let (kind,p) := policy i cl.peer
    visitAs cl closed kind p)

theorem broadcast_at (name : String) (args : Array Json) (slots : List (Client × Bool))
    (policy : Nat → Peer → String × Refusal.Policy) (i : Nat) (cl : Client) (closed : Bool)
    (atSlot : slots[i]? = some (cl,closed)) :
    (broadcast name args slots policy)[i]? =
      some ((bind name args).bind (push (visitAs cl closed (policy i cl.peer).1 (policy i cl.peer).2))) := by
  simp [broadcast,fanout,List.getElem?_map,List.getElem?_zipIdx,atSlot]

/-- Holding the selected subscription and its policy sample fixed, changing
    the rest of the subscriber list and their grants cannot change its packet. -/
theorem recipient_independent (name : String) (args : Array Json) (left right : List (Client × Bool))
    (p q : Nat → Peer → String × Refusal.Policy) (i j : Nat) (cl : Client) (closed : Bool)
    (hl : left[i]? = some (cl,closed)) (hr : right[j]? = some (cl,closed))
    (same : p i cl.peer = q j cl.peer) :
    (broadcast name args left p)[i]? = (broadcast name args right q)[j]? := by
  rw [broadcast_at _ _ _ _ _ _ _ hl,broadcast_at _ _ _ _ _ _ _ hr,same]

theorem excluded (name : String) (args : Array Json) (visits : List Visit)
    (other : catalog.lookup name = none ∨ catalog.lookup name = some .waterfall) :
    fanout name args visits = visits.map (fun _ => none) := by
  rcases other with h|h <;> simp [fanout,bind,h,readers]

theorem default_member_silent (name : String) (args : Array Json) (visits : List Visit)
    (i : Nat) (v : Visit) (atVisit : visits[i]? = some v)
    (member : v.client.answers = false) (role : v.access.kindNow ≠ "owner")
    (absent : v.access.available = false) :
    (fanout name args visits)[i]? = some none := by
  simp only [fanout,List.getElem?_map,atVisit,Option.map_some]
  cases h : bind name args with
  | none => rfl
  | some n =>
    cases hp : push v n with
    | none => simp [hp]
    | some pkt =>
      have got : (fanout name args visits)[i]? = some (some pkt) := by simp [fanout,atVisit,h,hp]
      obtain ⟨_,_,_,_,_,_,pass⟩ := (recipient_iff _ _ _ _ _ atVisit _).1 got
      simp [member,role,absent] at pass

/-- A typed session-id argument at the position selected by the actual source
    reader authorizes exactly that session, even in the presence of other args. -/
theorem session_target (name kind sid : String) (args : Array Json) (m : Mode)
    (registered : catalog.lookup name = some m)
    (source : (m = .first kind ∧ args[0]? = some (.str sid)) ∨
      ∃ key obj, m = .field kind key ∧ args[0]? = some (.obj obj) ∧
        ((Json.obj obj).getObjVal? key).toOption = some (.str sid))
    (nonempty : sid.isEmpty = false) :
    ((bind name args).bind fun n => Resolution.notificationResources n.readers) =
      some [⟨kind,some sid⟩] := by
  have singleton : Resolution.notificationResources [(kind,.value (.str sid))] = some [⟨kind,some sid⟩] := by
    have value : (Json.str sid).getStr?.toOption = some sid := rfl
    have ne : sid ≠ "" := by simpa using nonempty
    simp [Resolution.notificationResources,Resolution.readerIds,Resolution.jsonId,Remote.collectGroups,value,ne]
  rcases source with ⟨rfl,h⟩ | ⟨k,obj,rfl,h,hv⟩
  · simpa [bind,registered,readers,first,h] using singleton
  · simpa [bind,registered,readers,field,h,hv] using singleton

/-- A Host emit may never enter the notification queue; control frames and
    other producers can still write on the same socket. -/
inductive Activity
  | emit (name : String) (args : Array Json) (kind : String) (policy : Refusal.Policy) (closed : Bool)
  | take (cancelled previousFailed : Bool)
  | external (packet : Json)
  | start (ready : Bool)
  | release

def tick (cl : Client) : Activity → Option NotificationTrace.Tick
  | .emit name args kind p closed => (bind name args).map fun n => .publish n (visitAs cl closed kind p).access closed
  | .take cancelled failed => some (.take cancelled failed)
  | .external j => some (.external j)
  | .start ready => some (.start ready)
  | .release => some .release

def writes (cl : Client) (id : String) (history : List Activity) :=
  Downlink.writes ⟨[],false⟩ (NotificationTrace.compile cl id ⟨[],false⟩ (history.filterMap (tick cl)))

theorem stock_write_origin (cl : Client) (id : String) (history : List Activity) (pkt : Json)
    (sent : pkt ∈ writes cl id history) :
    Activity.external pkt ∈ history ∨ ∃ name args kind p n,
      Activity.emit name args kind p false ∈ history ∧ bind name args = some n ∧
      publication cl (visitAs cl false kind p).access n = some (wire n) ∧
      pkt = DownlinkWire.item id (some (wire n)) := by
  rcases NotificationTrace.written_origin cl id _ pkt sent with external | ⟨n,ac,emitted,pass,shape⟩
  · obtain ⟨src,mem,step⟩ := List.mem_filterMap.mp external
    cases src <;> simp [tick,Option.map_eq_some_iff] at step
    subst_vars
    exact Or.inl mem
  · obtain ⟨src,mem,step⟩ := List.mem_filterMap.mp emitted
    cases src <;> simp [tick,Option.map_eq_some_iff] at step
    obtain ⟨bound,rfl,rfl,rfl⟩ := step
    exact Or.inr ⟨_,_,_,_,n,mem,bound,pass,shape⟩

/-- From empty queues, a non-answering non-owner with no registered policy
    receives no stock notification by this path across any finite schedule. -/
theorem default_writes_external (cl : Client) (id : String) (history : List Activity) (pkt : Json)
    (member : cl.answers = false)
    (roles : ∀ name args kind p, Activity.emit name args kind p false ∈ history → kind ≠ "owner" ∧ p = .absent)
    (sent : pkt ∈ writes cl id history) : Activity.external pkt ∈ history := by
  rcases stock_write_origin cl id history pkt sent with external | ⟨name,args,kind,p,n,h,_,pass,_⟩
  · exact external
  · obtain ⟨role,rfl⟩ := roles name args kind p h
    obtain ⟨_,granted⟩ := (publication_iff ..).1 pass
    simp [visitAs,Refusal.available,member,role] at granted

inductive Space | reference | record deriving DecidableEq, Repr
def channel : Space → String | .reference => refName | .record => recordName

theorem credential_global (s : Space) : catalog.lookup (channel s) = some Mode.global := by cases s <;> decide

theorem session_grant (name sid : String) (args : Array Json) (v : Visit) (n : Notification) (pkt : Json)
    (bound : bind name args = some n)
    (target : ((bind name args).bind fun frame => Resolution.notificationResources frame.readers) = some [Remote.session sid])
    (member : v.client.answers = false) (role : v.access.kindNow ≠ "owner") (sent : push v n = some pkt) :
    pkt = wire n ∧ v.access.available = true ∧ Remote.permittedAt v.access.permissions ("event:" ++ n.name) 0 (Remote.session sid) := by
  rw [bound] at target
  cases hc : v.closed <;> simp [push,hc] at sent
  obtain ⟨packet,pass⟩ := (publication_iff ..).1 sent
  rcases pass with owner|⟨rs,hr,owner|⟨ok,all⟩⟩
  · simp [member] at owner
  · exact False.elim (role owner)
  · change Resolution.notificationResources n.readers = some [Remote.session sid] at target
    rw [target] at hr
    cases hr
    exact ⟨packet,ok,all 0 _ rfl⟩

def credentialPacket (s : Space) (key : String) := wire ⟨channel s,#[.str key],[]⟩

theorem credential_delivery (s : Space) (key : String) (visits : List Visit)
    (i : Nat) (v : Visit) (atVisit : visits[i]? = some v) (pkt : Json) :
    (fanout (channel s) #[.str key] visits)[i]? = some (some pkt) ↔
      v.closed = false ∧ pkt = credentialPacket s key ∧
      (v.client.answers = true ∨ v.access.kindNow = "owner" ∨
        (v.access.available = true ∧ Remote.permittedAt v.access.permissions ("event:" ++ channel s) 0 Remote.global)) := by
  have reg := recipient_iff (channel s) #[.str key] visits i v atVisit pkt
  have target : Resolution.notificationResources [] = some [Remote.global] := rfl
  rw [reg]
  constructor
  · rintro ⟨m,rs,hm,hr,opened,packet,pass⟩
    rw [credential_global] at hm
    cases hm
    cases hr
    refine ⟨opened,packet,?_⟩
    rcases pass with owner|⟨targets,ht,gr⟩
    · exact Or.inl owner
    · rw [target] at ht
      cases ht
      rcases gr with owner|⟨ok,each⟩
      · exact Or.inr (Or.inl owner)
      · exact Or.inr (Or.inr ⟨ok,each 0 _ rfl⟩)
  · rintro ⟨opened,packet,pass⟩
    refine ⟨.global,[],credential_global s,rfl,opened,packet,?_⟩
    rcases pass with owner|owner|⟨ok,grant⟩
    · exact Or.inl owner
    · exact Or.inr ⟨_,target,Or.inl owner⟩
    · refine Or.inr ⟨_,target,Or.inr ⟨ok,?_⟩⟩
      intro j r idx
      cases j <;> simp_all

/-- Parsed Map order and its lookup at the observed instant. The record
    comparator is the provider's sameJsonValue observation, including absence. -/
structure Snapshot (α : Type) where
  keys : List String
  get : String → Option α

def changed (same : Option α → Option α → Bool) (prev next : Snapshot α) :=
  ((prev.keys ++ next.keys).eraseDups).filter fun k => !same (prev.get k) (next.get k)

theorem changed_iff (same : Option α → Option α → Bool) (prev next : Snapshot α) (k : String) :
    k ∈ changed same prev next ↔ (k ∈ prev.keys ∨ k ∈ next.keys) ∧ same (prev.get k) (next.get k) = false := by
  simp [changed]

def notices (same : Option β → Option β → Bool) (p q : Snapshot String) (r s : Snapshot β) :=
  (changed (· == ·) p q).map (Space.reference, ·) ++ (changed same r s).map (Space.record, ·)

def deliverFrom (atDelivery : Nat → Visit) : Nat → List (Space × String) → List Json
  | _, [] => []
  | i,(s,k)::rest =>
    ((bind (channel s) #[.str k]).bind (push (atDelivery i))).toList ++ deliverFrom atDelivery (i+1) rest

def delivered (atDelivery : Nat → Visit) := deliverFrom atDelivery 0

def unpack (packet : Json) : Option (Space × String) := do
  let name ← ((← (packet.getObjVal? "event").toOption).getStr?).toOption
  let args ← ((← (packet.getObjVal? "args").toOption).getArr?).toOption
  let key ← (← args[0]?).getStr?.toOption
  if name = refName then some (.reference,key)
  else if name = recordName then some (.record,key) else none

theorem unpack_credential (s : Space) (key : String) :
    unpack (credentialPacket s key) = some (s,key) := by cases s <;> rfl

/-- The observer who receives every credential notification can recover the
    exact ordered kind and key history. This is the public change pattern. -/
theorem recover_updates (atDelivery : Nat → Visit) (offset : Nat) (updates : List (Space × String))
    (owner : ∀ i, (atDelivery i).client.answers = true) (openQ : ∀ i, (atDelivery i).closed = false) :
    (deliverFrom atDelivery offset updates).filterMap unpack = updates := by
  induction updates generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,k⟩
    have emitted : (bind (channel s) #[.str k]).bind (push (atDelivery offset)) =
        some (credentialPacket s k) := by
      simp [bind,credential_global,readers,push,openQ,publication,queued,owner,Pure.feedSelect,credentialPacket]
    simp [deliverFrom,emitted,unpack_credential,ih]

theorem changed_invariant (eq₁ : Option α → Option α → Bool) (eq₂ : Option β → Option β → Bool)
    (p q : Snapshot α) (r s : Snapshot β) (prev : p.keys = r.keys) (next : q.keys = s.keys)
    (compare : ∀ k, k ∈ p.keys ++ q.keys → eq₁ (p.get k) (q.get k) = eq₂ (r.get k) (s.get k)) :
    changed eq₁ p q = changed eq₂ r s := by
  unfold changed
  rw [← prev,← next]
  apply List.filter_congr
  intro k mem
  rw [compare k (by simpa using mem)]

/-- Preserve key order, the reference/record change pattern and the recipient's
    policy and queue observations at each event (these may vary between events).
    The actual reference values and record contents may differ in the two runs. -/
theorem credential_noninterference (atDelivery : Nat → Visit) (eq₁ : Option α → Option α → Bool)
    (eq₂ : Option β → Option β → Bool) (p q p' q' : Snapshot String) (r s : Snapshot α) (r' s' : Snapshot β)
    (pk : p.keys = p'.keys) (qk : q.keys = q'.keys) (rk : r.keys = r'.keys) (sk : s.keys = s'.keys)
    (refs : ∀ k, k ∈ p.keys ++ q.keys → (p.get k == q.get k) = (p'.get k == q'.get k))
    (records : ∀ k, k ∈ r.keys ++ s.keys → eq₁ (r.get k) (s.get k) = eq₂ (r'.get k) (s'.get k)) :
    delivered atDelivery (notices eq₁ p q r s) = delivered atDelivery (notices eq₂ p' q' r' s') := by
  rw [notices,notices,changed_invariant _ _ _ _ _ _ pk qk refs,changed_invariant _ _ _ _ _ _ rk sk records]

end HarnessSecurity.StockEvents
