import MuxAdmission
import ResourceResolution
import «EventFeedProgram.types»

namespace HarnessSecurity.EventFeed
open Lean Pure Remote
abbrev Peer := HostAdmission.Peer

structure Client where
  id : String
  peer : Peer
  answers : Bool
  deriving DecidableEq

def emptyArgs (payload : Json) :=
  (HttpRouting.arguments payload).any fun args => (args.getObj?.toOption).any fun obj => obj.size == 0

/-- A finite prefix of UUID draws models termination without assuming that a
random generator never repeats. The source loop has no intervening await. -/
def subscribe (bound : Option Peer) (live : Peer → Bool) (interactions role : Peer → String)
    (payload : Json) (registered : Bool) (used draws : List String) : Option Client := do
  let p ← bound
  if live p && interactions p == "answer" && emptyArgs payload && registered then
    let id ← draws.find? (fun k => !used.contains k)
    return ⟨id,p,feedAnswers (role p)⟩
  else none

theorem subscription_iff (bound : Option Peer) (live : Peer → Bool) (interactions role : Peer → String)
    (payload : Json) (registered : Bool) (used draws : List String) (c : Client) :
    subscribe bound live interactions role payload registered used draws = some c ↔
    bound = some c.peer ∧ live c.peer = true ∧ interactions c.peer = "answer" ∧
    emptyArgs payload = true ∧ registered = true ∧
    draws.find? (fun k => !used.contains k) = some c.id ∧ c.answers = (role c.peer == "owner") := by
  cases c with
  | mk id p answers =>
    cases bound with
    | none => simp [subscribe]
    | some q =>
      cases h : draws.find? (fun k => !used.contains k) <;>
        simp [subscribe,feedAnswers] at h ⊢ <;> grind [Option.bind_eq_some_iff]

theorem excludes_registered_id (used draws : List String) (id : String)
    (found : draws.find? (fun k => !used.contains k) = some id) : id ∉ used := by
  simpa using List.find?_some found

structure Notification where
  name : String
  args : Array Json
  readers : List (String × Resolution.ReadResult)

structure Access where
  kindNow : String
  available : Bool
  permissions : Snapshot

/-- Notification values have already passed assertRemoteEventFrame. Resource
readers are evaluated once per broadcast when the first non-answerer needs them.
One notification carries one snapshot of those reader results. -/
def permitted (a : Access) (event : String) (rs : List Resource) :=
  a.kindNow == "owner" || (a.available && resourceChecks a.permissions (feedAction event) 0 rs)

def queued (c : Client) (a : Access) (n : Notification) :=
  let resources := Resolution.notificationResources n.readers
  feedSelect c.answers resources.isNone
    (if resources.any (permitted a n.name) then "allow" else "deny")

def wire (n : Notification) := Json.mkObj [("type",toJson feedType),("event",toJson n.name),("args",.arr n.args)]

/-- The observation is the argument of queue.push. It contains the original
whole argument array. Admission of each client samples its own policy. -/
def publication (c : Client) (a : Access) (n : Notification) : Option Json :=
  if queued c a n then some (wire n) else none

theorem publication_iff (c : Client) (a : Access) (n : Notification) (j : Json) :
    publication c a n = some j ↔ j = wire n ∧
    (c.answers = true ∨ ∃ rs, Resolution.notificationResources n.readers = some rs ∧
      (a.kindNow = "owner" ∨ (a.available = true ∧ ∀ i r, rs[i]? = some r →
        permittedAt a.permissions ("event:" ++ n.name) i r))) := by
  unfold publication queued
  cases h : Resolution.notificationResources n.readers with
  | none => cases ha : c.answers <;> simp [feedSelect]
            grind
  | some rs =>
    cases ha : c.answers with
    | true => simp [feedSelect]; exact eq_comm
    | false =>
      have ok : permitted a n.name rs = true ↔ a.kindNow = "owner" ∨
          (a.available = true ∧ ∀ i r, rs[i]? = some r → permittedAt a.permissions ("event:" ++ n.name) i r) := by
        simp [permitted,feedAction,all_resources_iff]
      simp [feedSelect,← ok]
      grind

def visible (c : Client) (events : List (Access × Notification)) :=
  events.filterMap fun (a,n) => publication c a n

theorem hidden_history (c : Client) (earlier later hidden : List (Access × Notification))
    (denied : ∀ e ∈ hidden, queued c e.1 e.2 = false) :
    visible c (earlier ++ hidden ++ later) = visible c (earlier ++ later) := by
  have h : visible c hidden = [] := by
    induction hidden with
    | nil => rfl
    | cons head tail ih =>
      rcases head with ⟨a,n⟩
      have no := denied (a,n) (by simp)
      have rest := ih (fun e he => denied e (by simp [he]))
      simpa [visible,publication,no] using rest
  simpa [visible,List.filterMap_append] using congrArg (fun xs => visible c earlier ++ xs ++ visible c later) h

/-- One resumption of the source queue iterator. A closed queue with retained
frames can still yield. An aborted signal prevents even the buffered yield. -/
inductive Read | item (value : Json) | stop | wait
def poll (buffer : List Json) (closed aborted : Bool) : Read :=
  if feedYield buffer.length aborted then (buffer.head?.map Read.item).getD .wait
  else if feedStop closed aborted then .stop else .wait

theorem aborted_queue (buffer : List Json) (closed : Bool) : poll buffer closed true = .stop := by
  simp [poll,feedYield,feedStop]

theorem yielded_iff (buffer : List Json) (closed aborted : Bool) (v : Json) :
    poll buffer closed aborted = .item v ↔ aborted = false ∧ buffer.head? = some v := by
  cases buffer <;> cases aborted <;> cases closed <;> simp [poll,feedYield,feedStop]

def readPublication (c : Client) (a : Access) (n : Notification) (closedAtPush closedAtRead aborted : Bool) :=
  poll (if closedAtPush then [] else (publication c a n).toList) closedAtRead aborted

theorem from_empty_inbox (c : Client) (a : Access) (n : Notification) (closedAtPush closedAtRead aborted : Bool)
    (j : Json) : readPublication c a n closedAtPush closedAtRead aborted = .item j ↔
    aborted = false ∧ closedAtPush = false ∧ publication c a n = some j := by
  unfold readPublication
  rw [yielded_iff]
  cases closedAtPush <;> cases publication c a n <;> simp

/-- After the ready frame, a subscriber whose principal stays non-owner
can read a fresh broadcast from its empty queue only on an authorized event.
The policy action is based on the event name, not on a request parameter. -/
theorem member_read_requires_grant (bound : Option Peer) (live : Peer → Bool) (interactions role : Peer → String)
    (payload : Json) (registered : Bool) (used draws : List String) (c : Client) (a : Access) (n : Notification)
    (closedAtPush closedAtRead aborted : Bool) (j : Json)
    (subscribed : subscribe bound live interactions role payload registered used draws = some c)
    (member : role c.peer ≠ "owner") (unchanged : a.kindNow = role c.peer)
    (read : readPublication c a n closedAtPush closedAtRead aborted = .item j) :
    bound = some c.peer ∧ aborted = false ∧ closedAtPush = false ∧ j = wire n ∧
      ∃ rs, Resolution.notificationResources n.readers = some rs ∧ a.available = true ∧
        ∀ i r, rs[i]? = some r → permittedAt a.permissions ("event:" ++ n.name) i r := by
  obtain ⟨boundPeer,_,_,_,_,_,answers⟩ := (subscription_iff ..).mp subscribed
  obtain ⟨alive,openQueue,issued⟩ := (from_empty_inbox ..).mp read
  obtain ⟨value,auth⟩ := (publication_iff ..).mp issued
  refine ⟨boundPeer,alive,openQueue,value,?_⟩
  simpa [answers,unchanged,member] using auth

end HarnessSecurity.EventFeed
