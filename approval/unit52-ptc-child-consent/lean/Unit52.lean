import Model
import Lean.Data.Json
open Lean

namespace Unit52

attribute [local simp] Model.consent

structure Consent where
  parent : Bool
  child : Bool

def canWrite (c : Consent) := Model.consent c.parent c.child

theorem both_grants_required (c : Consent) :
    canWrite c = true ↔ c.parent = true ∧ c.child = true := by simp [canWrite]

theorem parent_grant_alone : canWrite ⟨true, false⟩ = false := rfl

theorem parent_refusal (child : Bool) : canWrite ⟨false, child⟩ = false := rfl

inductive ConsentStage | parentPending | childPending | denied | ready | written
  deriving DecidableEq
inductive ConsentEvent | parentReply (allowed : Bool) | childReply (allowed : Bool) | write
  deriving DecidableEq

def step (s : ConsentStage) (e : ConsentEvent) : ConsentStage :=
  match s, e with
  | .parentPending, .parentReply true => .childPending
  | .childPending, .childReply true => .ready
  | .parentPending, .parentReply false | .childPending, .childReply false => .denied
  | .ready, .write => .written
  | _, _ => s

theorem denial_absorbs_arbitrary_suffix (events : List ConsentEvent) :
    events.foldl step .denied = .denied := by
  induction events with
  | nil => rfl
  | cons e rest ih => simpa [step] using ih

theorem write_requires_ordered_consent (p c : Bool) :
    ([.parentReply p, .childReply c, .write].foldl step .parentPending = .written) ↔
      p = true ∧ c = true := by cases p <;> cases c <;> decide

theorem early_child_grant_is_not_banked :
    [.childReply true, .parentReply true, .write].foldl step .parentPending = .childPending := rfl

structure ChildConsentTrace where
  asked : List String
  decisions : List Model.ApprovalOutcomeText
  presentBeforeAnswer : List Bool
  content : Option String
  deriving FromJson

def judge (mode : String) (t : ChildConsentTrace) : Option String := Id.run do
  if !["deny-root", "deny-child", "allow-child"].contains mode then return some "scenario"
  let c := Consent.mk (mode != "deny-root") (mode == "allow-child")
  let afterParent := step .parentPending (.parentReply c.parent)
  let final := step (step afterParent (.childReply c.child)) .write
  let ids := if afterParent = .childPending then ["u52-root", "u52-root:ptc:1"] else ["u52-root"]
  let decisions := if afterParent = .childPending then ["allowed-once", if c.child then "allowed-once" else "rejected"] else ["rejected"]
  if t.asked != ids then return some "approval binding"
  if t.decisions != decisions then return some "decisions"
  if t.presentBeforeAnswer != List.replicate ids.length false then return some "before decision"
  if t.content != (if final = .written then some "unit52 consent" else none) then return some "file effect"
  return none

def predict (i : Bool × Bool) : Json :=
  let after := step .parentPending (.parentReply i.1)
  let final := step (step after (.childReply i.2)) .write
  let waiting := if after == .childPending then [.parentPending, after] else [.parentPending]
  Json.mkObj [("before", toJson (waiting.map fun s => s == .written)), ("asks",toJson (if after == .childPending then ["u52-root","u52-root:ptc:1"] else ["u52-root"])),
    ("content",toJson (if final == .written then some "unit52 consent" else none))]

/-- Observable approval-journal prefixes. A decision closes its own ID before
    the next ask is published. The write may happen only after the child grant. -/
def journalSteps (answers : Bool × Bool) : List Json := Id.run do
  let root := "u52-root"
  let child := root ++ ":ptc:1"
  let outcome := fun (b : Bool) => if b then "allowed-once" else "rejected"
  let frame := fun (pending : List String) (decided : List (String × String)) (written : Bool) =>
    Json.mkObj [("pending", toJson pending), ("decided", toJson decided), ("written", toJson written)]
  let rootDecision := [(root, outcome answers.1)]
  let mut rows := [frame [root] [] false, frame [] rootDecision false]
  let stage := step .parentPending (.parentReply answers.1)
  let mut decisions := rootDecision
  if stage == .childPending then
    rows := rows ++ [frame [child] rootDecision false]
    decisions := decisions ++ [(child, outcome answers.2)]
    rows := rows ++ [frame [] decisions false]
  let final := step (step stage (.childReply answers.2)) .write
  return rows ++ [frame [] decisions (final == .written)]


def visibleControls (answers : Bool × Bool) : List (Bool × Bool) :=
  let parent := ConsentStage.parentPending
  let child := step parent (.parentReply answers.1)
  let terminal := step (step child (.childReply answers.2)) .write
  let controls := fun (s : ConsentStage) => (decide (s = .parentPending),decide (s = .childPending))
  [controls parent] ++ (if child == .childPending then [controls child] else []) ++
    [controls terminal,controls terminal]


inductive ResponseOp | retiredChild | parentAllow | parentDeny | childAllow | childDeny
  deriving FromJson
def replySteps (ops : List ResponseOp) : List Json := Id.run do
  let mut s := ConsentStage.parentPending
  let mut prior := ConsentStage.written
  let mut decisions : List (String × Bool) := []
  let mut rows := #[]
  for op in ops do
    let (slot,choice,event) := match op with
      | .retiredChild => ("retired",true,ConsentEvent.childReply true)
      | .parentAllow => ("parent",true,ConsentEvent.parentReply true)
      | .parentDeny => ("parent",false,.parentReply false)
      | .childAllow => ("child",true,.childReply true)
      | .childDeny => ("child",false,.childReply false)
    let retired := slot == "retired"
    let before := if retired then prior else s
    let after := step before event
    if retired then prior := after else s := after
    if !retired && before != after then decisions := decisions ++ [(slot,choice)]
    -- The same owner stream remains live throughout. Receipt and settlement are separate.
    rows := rows.push <| Json.mkObj [("acknowledged",toJson true),("changed",toJson (before != after)),
      ("pending",toJson (if s == .parentPending || s == .childPending then 1 else 0)),
      ("decisions",toJson decisions)]
  return rows.toList

def outstanding : ConsentStage → Model.ConsentGate Nat
  | .parentPending => .waiting [0,1] | .childPending => .waiting [1]
  | .denied => .denied | .ready => .waiting [] | .written => .performed

def consentRefinement : Smh.Refinement
    (⟨.parentPending,step⟩ : Smh.Machine ConsentStage ConsentEvent)
    (Model.orderedConsent ([0,1] : List Nat)) where
  state := outstanding
  event | .parentReply v => some (.answer 0 v) | .childReply v => some (.answer 1 v) | .write => some .perform
  init := rfl
  step s e := by
    cases e with
    | parentReply v | childReply v => cases v <;> cases s <;> rfl
    | write => cases s <;> rfl

def sessionField (k : Model.CardOccurrence) : Smh.Refinement
    (Model.inFlightProtocol k {} Model.SurfaceOp.grantLevel) (Model.orderedConsent ([0,1] : List Nat)) :=
  Model.consentProjection k {}

theorem session_matches_component (k : Model.CardOccurrence)  (events : List (ConsentEvent)) :
    let r := consentRefinement
    let inputs := events.filterMap r.event
    r.state ((⟨.parentPending,step⟩ : Smh.Machine ConsentStage _).run events) = (sessionField k).state
      ((Model.inFlightProtocol k {} Model.SurfaceOp.grantLevel).run inputs) := by
  apply Model.same_protocol_trace (consentRefinement) (sessionField k)
  simp [sessionField,Model.consentProjection]

theorem sessionFieldMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionField k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionFieldDecoder (k : Model.CardOccurrence) : Model.LiveDecoderFor (sessionField k) where
  read
    | .signal j (.grantLevel val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionFieldExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionField k) (sessionFieldDecoder k)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionField k) (sessionFieldMixed k) (sessionFieldDecoder k)

theorem consentRefinementInHost :
    Model.HostSubstitution (consentRefinement) :=
  Model.substituteInHost _

theorem sessionFieldInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionFieldExecution k)) :=
  Model.replayInHost _

end Unit52
