import Lean.Data.Json

/-! Independent judges for rule 2 of `spec/isolation/unit24-web-identity.md` on the
gateway component: an approval reply needs an interactive owner Peer and binds to the
event stream and event ID that Peer holds. They read the operations and observed
rows and do not use the semantic model. -/

open Lean

namespace Unit24.Rules

/-! ### A share viewer and the owner on one pending approval -/

structure InteractionInput where
  ops : List String
  deriving FromJson

structure InteractionRow where
  receipt : String
  pending : Nat
  decisions : List String
  changed : Bool
  deriving FromJson

structure InteractionAnswer where
  value : List InteractionRow
  deriving FromJson

def interactionRun (decided : Bool) : List String → List InteractionRow → Bool
  | [], [] => true
  | op :: ops, r :: rs =>
      if op == "inspectReader" then
        -- A viewer is refused and changes nothing.
        r.receipt != "ok" && !r.changed && r.pending == (if decided then 0 else 1) &&
          r.decisions == (if decided then ["allowed-once"] else []) && interactionRun decided ops rs
      else
        -- The owner's reply settles the approval once; a repeated reply decides nothing.
        r.decisions == ["allowed-once"] && r.pending == 0 && r.changed == !decided &&
          (decided || r.receipt == "ok") && interactionRun true ops rs
  | _, _ => false

def InteractionSpec (i : InteractionInput) (o : InteractionAnswer) : Prop :=
  interactionRun false i.ops o.value = true

instance (i : InteractionInput) (o : InteractionAnswer) : Decidable (InteractionSpec i o) := by
  unfold InteractionSpec; infer_instance

/-! ### Owner Peers without interactions or without the stream -/

structure PeerInput where
  ops : List String
  deriving FromJson

structure PeerRow where
  receipt : Bool
  decisions : List (List String)
  deriving FromJson

structure PeerAnswer where
  value : List PeerRow
  deriving FromJson

def peerRun (first second : Bool) : List String → List PeerRow → Bool
  | [], [] => true
  | op :: ops, r :: rs =>
      let first' := first || op == "first"
      let second' := second || op == "second"
      let shown := fun d => if d then ["allowed-once"] else []
      -- A Peer without interactions, or another Peer than the stream's holder, is refused.
      ((op != "passive" && op != "otherPeer") || !r.receipt) &&
      -- The holder's first reply to an event succeeds.
      (!(op == "first" && !first) || r.receipt) && (!(op == "second" && !second) || r.receipt) &&
      r.decisions == [shown first', shown second'] && peerRun first' second' ops rs
  | _, _ => false

def PeerSpec (i : PeerInput) (o : PeerAnswer) : Prop := peerRun false false i.ops o.value = true

instance (i : PeerInput) (o : PeerAnswer) : Decidable (PeerSpec i o) := by unfold PeerSpec; infer_instance

/-! ### Rules 1 and 3: the access policy for the owner and a share viewer -/

structure PolicyInput where
  owner : Bool
  shared : Bool
  deriving FromJson

structure PolicyAnswer where
  timeline : Bool
  answer : Bool
  files : List Bool
  deriving FromJson

/-- The owner may read the timeline, answer events and read workspace files. A viewer
reads the timeline only while the share admits it, and never answers or reads files. -/
def PolicySpec (i : PolicyInput) (o : PolicyAnswer) : Prop :=
  o.timeline = (i.owner || i.shared) ∧ o.answer = i.owner ∧ o.files = [i.owner, i.owner, i.owner]

instance (i : PolicyInput) (o : PolicyAnswer) : Decidable (PolicySpec i o) := by
  unfold PolicySpec; infer_instance

/-! ### Rule 3: the media route for the owner and a share viewer -/

structure RouteInput where
  ops : List String
  deriving FromJson

structure RouteRow where
  timeline : Bool
  status : List Nat
  fileBodies : List (Option String)
  handlerVisits : Nat
  deriving FromJson

structure RouteAnswer where
  value : List RouteRow
  deriving FromJson

/-- A viewer's GET and HEAD are refused before the media handler runs, whatever the
share state; the owner's reach it and read the file. -/
def routeRun (shared : Bool) (visits : Nat) : List String → List RouteRow → Bool
  | [], [] => true
  | op :: ops, r :: rs =>
      let shared := if op == "share" then true else if op == "unshare" then false else shared
      let owner := op == "inspectOwner"
      let inspect := op.startsWith "inspect"
      let visits := if inspect && owner then visits + 2 else visits
      r.timeline == (owner || shared) && r.handlerVisits == visits &&
        (if !inspect then r.status.isEmpty && r.fileBodies.isEmpty
         else if owner then r.status == [200, 200] && r.fileBodies == [some "sample", some ""]
         else r.status.all (· ≥ 400) && r.status.length == 2 && r.fileBodies == [none, none]) &&
        routeRun shared visits ops rs
  | _, _ => false

def RouteSpec (i : RouteInput) (o : RouteAnswer) : Prop := routeRun false 0 i.ops o.value = true

instance (i : RouteInput) (o : RouteAnswer) : Decidable (RouteSpec i o) := by unfold RouteSpec; infer_instance

end Unit24.Rules
