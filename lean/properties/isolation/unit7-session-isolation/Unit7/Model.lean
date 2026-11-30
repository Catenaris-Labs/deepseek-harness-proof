import Model
import Lean.Data.Json


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Unit7

attribute [local simp] Model.lookupGranted

inductive Owner | a | b
  deriving DecidableEq, FromJson, ToJson

def Owner.other : Owner → Owner
  | .a => .b
  | .b => .a

inductive Handle | primary | duplicate | peer
  deriving DecidableEq

inductive Subject | a | b | restored | agentless
  deriving DecidableEq

def Subject.live : Subject → Option Owner
  | .a => some .a
  | .b => some .b
  | _ => none

def Owner.subject : Owner → Subject
  | .a => .a
  | .b => .b

inductive Root | workspaceA | workspaceB | fallback | shared | extra
  deriving DecidableEq, ToJson

def Owner.workspace : Owner → Root
  | .a => .workspaceA
  | .b => .workspaceB

abbrev Grants := Owner → Handle → Bool

structure Change where
  owner : Owner
  handle : Handle
  active : Bool

structure Policy where
  sessionId : Model.SessionId
  workspace : Root
  extra : List Root
  mode : String := "workspace-write"
  deriving DecidableEq, ToJson

structure SessionGrants where
  grants : Grants := fun _ _ => false
  retained : List Policy := []

def applyChange (s : SessionGrants) (c : Change) : SessionGrants :=  -- S2
  { s with grants := fun owner handle =>
      if owner = c.owner ∧ handle = c.handle then c.active else s.grants owner handle }

def hasExtra (grants : Grants) (owner : Owner) : Bool :=
  grants owner .primary || grants owner .duplicate || grants owner .peer

def resolve (s : SessionGrants) (restoredFrom : Owner) (subject : Subject) : Policy :=  -- S1
  let sessionId := match subject with
    | .a => ⟨"a"⟩
    | .b => ⟨"b"⟩
    | .restored => if restoredFrom = .a then ⟨"a"⟩ else ⟨"b"⟩
    | .agentless => ⟨"agentless"⟩
  let workspace := match subject with
    | .restored => restoredFrom.workspace
    | .agentless => .fallback
    | _ => (subject.live.map Owner.workspace).getD .fallback
  let extra := match subject.live with
    | some owner => if hasExtra s.grants owner then [.shared, .extra] else [.shared]
    | none => [.shared]
  ⟨sessionId, workspace, extra, "workspace-write"⟩

def capture (s : SessionGrants) (owner : Owner) : SessionGrants :=  -- S3
  { s with retained := s.retained ++ [resolve s owner owner.subject] }

def writable (policy : Policy) (root : Root) : Bool :=
  Model.lookupGranted policy.workspace policy.extra root

def replay (s : SessionGrants) : List Change → List SessionGrants
  | [] => [s]
  | c :: rest => s :: replay (applyChange s c) rest

/-- A denied target yields a structured denial and is left unchanged. -/
def write (policy : Policy) (root : Root) (before : String) : String × String :=  -- S4
  if writable policy root then ("ok", "written") else ("FS_SANDBOX_DENIED", before)

inductive Plan | single | duplicate | overlap
  deriving FromJson

inductive Revocation | explicit | unload
  deriving FromJson

structure WorkspaceInput where
  owner : Owner
  plan : Plan
  revocation : Revocation
  seeded : Bool
  deriving FromJson

def tail (owner : Owner) : Plan → List Change
  | .single => [⟨owner, .primary, false⟩]
  | .duplicate => [⟨owner, .duplicate, true⟩, ⟨owner, .primary, false⟩, ⟨owner, .duplicate, false⟩]
  | .overlap => [⟨owner.other, .peer, true⟩, ⟨owner, .primary, false⟩, ⟨owner.other, .peer, false⟩]

structure WriteObservation where
  root : Root
  code : String
  contents : String
  deriving ToJson

structure WorkspaceObservation where
  policy : Policy
  writes : List WriteObservation
  deriving ToJson

def observe (seeded : Bool) (policy : Policy) : WorkspaceObservation :=
  let before := if seeded then "original" else "missing"
  { policy, writes := [Root.workspaceA, .workspaceB, .fallback, .shared, .extra].map fun root =>
      let (code, contents) := write policy root before
      ⟨root, code, contents⟩ }

structure WorkspaceOutput where
  steps : List (List WorkspaceObservation)
  retained : List WorkspaceObservation
  deriving ToJson

def semantics (i : WorkspaceInput) : WorkspaceOutput :=
  let initial := capture {} i.owner
  let granted := capture (applyChange initial ⟨i.owner, .primary, true⟩) i.owner
  let states := initial :: replay granted (tail i.owner i.plan)
  let snapshot := fun s =>
    [Subject.a, .b, .restored, .agentless].map fun subject => observe i.seeded (resolve s i.owner subject)
  let final := states.getLastD initial
  ⟨states.map snapshot, (initial.retained ++ final.retained).map (observe i.seeded)⟩

/-- Capturing a policy and editing other owners or handles leave this grant intact. -/
inductive GrantEvent | edit (c : Change) | capture (o : Owner)

def handleId : Handle → Nat | .primary => 0 | .duplicate => 1 | .peer => 2

end Unit7
