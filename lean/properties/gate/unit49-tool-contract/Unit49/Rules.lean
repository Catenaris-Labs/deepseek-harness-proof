import Lean.Data.Json

/-! Independent judges for K1–K4 of `spec/gate/unit49-tool-contract.md`. They read the
inputs and observations and do not use the semantic model. -/

open Lean

namespace Unit49.Rules

/-! ### K1 K2: one call through the production pipeline -/

structure ContractInput where
  hide : Bool
  grant : Bool
  guardDenies : Bool
  short : Bool
  deriving FromJson

structure ContractAnswer where
  value : List String
  deriving FromJson

def stages (i : ContractInput) : List String :=
  if i.hide then ["hidden"]
  else ["listed", "prepare", "approval"] ++
    (if !i.grant then ["error"]
     else ["guard"] ++ (if i.guardDenies then ["error"]
                        else ["wrapper"] ++ (if i.short then [] else ["body"]) ++ ["success"]))

def ContractSpec (i : ContractInput) (o : ContractAnswer) : Prop := o.value = stages i

instance (i : ContractInput) (o : ContractAnswer) : Decidable (ContractSpec i o) := by
  unfold ContractSpec; infer_instance

/-! ### K3: supplied lineage reaches policy and body -/

structure LineageInput where
  parent : Nat
  root : String
  deriving FromJson

structure LineageAnswer where
  visits : List (Nat × String)
  sameLineage : Bool
  deriving FromJson

def LineageSpec (i : LineageInput) (o : LineageAnswer) : Prop :=
  o.visits = [(0, "root-a"), (0, "root-a"), (i.parent, i.root), (i.parent, i.root)] ∧
  o.sameLineage = (i.parent == 0 && i.root == "root-a")

instance (i : LineageInput) (o : LineageAnswer) : Decidable (LineageSpec i o) := by
  unfold LineageSpec; infer_instance

/-! ### K4: the step's tool set fixes one definition per name -/

structure Identity where
  session : String
  callId : String
  agent : Nat
  toolSet : Nat
  deriving FromJson, BEq

structure Checkpoint where
  identity : Identity
  parentToken : Option Nat
  root : String
  name : String
  args : String
  deriving FromJson

structure Checkpoints where
  approved : Checkpoint
  dispatched : Checkpoint
  deriving FromJson

structure ViewInput where
  catalog : List (String × Nat)
  checkpoints : Checkpoints
  deriving FromJson

structure Selection where
  definition : Option Nat
  parentMatches : Bool
  rootMatches : Bool
  invocationMatches : Bool
  deriving FromJson

structure ViewAnswer where
  value : List Selection
  deriving FromJson

def selection (catalog : List (String × Nat)) (a c : Checkpoint) : Selection :=
  let parent := a.parentToken == c.parentToken
  let root := a.root == c.root
  ⟨(catalog.find? (·.1 == c.name)).map (·.2), parent, root,
   parent && root && a.identity == c.identity && a.name == c.name && a.args == c.args⟩

def ViewSpec (i : ViewInput) (o : ViewAnswer) : Prop :=
  let a := i.checkpoints.approved
  let expected := [selection i.catalog a a, selection i.catalog a i.checkpoints.dispatched]
  (o.value.length == 2 && (o.value.zip expected).all fun (s, e) =>
    s.definition == e.definition && s.parentMatches == e.parentMatches &&
    s.rootMatches == e.rootMatches && s.invocationMatches == e.invocationMatches) = true

instance (i : ViewInput) (o : ViewAnswer) : Decidable (ViewSpec i o) := by unfold ViewSpec; infer_instance

end Unit49.Rules
