import ResultOwner
import SlotReferences
import ResultJournalFields

namespace HarnessSecurity.ResultJournal
open Lean ToolCompletion SlotReferences

structure Header where
  turn : Nat
  step : Nat
  uuid : String
  id : String

/-- On typed DSH results info is either absent or a structured object. -/
def info (r : Record) : Option Json := match r.status with
  | .success .. => none
  | .failure e => fld e "info"

def row (h : Header) (r : Record) : Json :=
  ResultJournalFields.data h.turn h.step
    (ResultJournalFields.message h.uuid h.id r.content (isFailure r)) (info r) r.metadata

/-- One invocation that actually reached finish. exec is an opaque live
object label. Dispatch supplies the selected callbacks; their reactions can
include a synchronous throw or a later rejection. -/
def deliveries (exec : Nat) (tool id : String) (obs : List (Json → Reaction)) (r : Record) :=
  (publish tool id obs r).delivered.map fun j => (exec,j)

theorem every_callback_same_invocation (exec : Nat) (tool id : String)
    (obs : List (Json → Reaction)) (r : Record) :
    deliveries exec tool id obs r = List.replicate obs.length (exec,pack r) := by
  induction obs with
  | nil => rfl
  | cons head tail ih =>
    change (exec,pack r) :: deliveries exec tool id tail r = _
    rw [ih]
    rfl

theorem reused_id_separate (a b : Nat) (distinct : a ≠ b) (tool id : String) (r s : Record)
    (left right : List (Json → Reaction)) (sample : Nat × Json)
    (seen : sample ∈ deliveries a tool id left r) : sample ∉ deliveries b tool id right s := by
  rw [every_callback_same_invocation] at seen ⊢
  intro other
  have ha := (List.mem_replicate.mp seen).2
  have hb := (List.mem_replicate.mp other).2
  exact distinct (Prod.mk.inj (ha.symm.trans hb)).1

theorem same_journal_fields (h : Header) (a b : Record)
    (content : a.content = b.content) (failed : isFailure a = isFailure b)
    (identity : info a = info b) (metadata : a.metadata = b.metadata) :
    row h a = row h b := by simp [row,content,failed,identity,metadata]

theorem success_value_not_recorded (h : Header) (v w : Json) (c d : Bool) (bs : Blocks)
    (m : Option Json) (xs ys : Option (List Json)) :
    row h ⟨.success v c,bs,m,xs⟩ = row h ⟨.success w d,bs,m,ys⟩ := rfl

/-- A prepared slot carries its live execution object. A synthetic skip
has no execution object and does not pass through finish/notifyResult. -/
structure Bound where
  exec : Option Nat
  result : Record

def notifyBound (tool id : String) (obs : List (Json → Reaction)) (v : Bound) :=
  match v.exec with
  | none => []
  | some exec => deliveries exec tool id obs v.result

def payload (h : Header) : Row Bound → Option Json
  | .result _ b v _ => some (row {h with id := b.id} v.result)
  | _ => none

/-- The same completed record supplies live delivery and the appended row.
The source sequence names the earlier call at that group and index even
with unrelated interleaved session events. -/
theorem completed_slot_evidence (plan : Nat → List Block) (before : Nat)
    (actions : List (Action Bound)) (g exec : Nat) (b : Block) (cell : Cell Bound)
    (raw : Record) (finish : Bound → Record) (obs : List (Json → Reaction)) (h : Header)
    (hb : (plan g)[(run plan true (initial before) actions).committed g]? = some b)
    (hc : (run plan true (initial before) actions).cells
      (g,(run plan true (initial before) actions).committed g) = some cell)
    (ready : cell.ready = some ⟨some exec,raw⟩) :
    let s := run plan true (initial before) actions
    let k := (g,s.committed g)
    let close := fun (v : Bound) => some {v with result := finish v}
    let result := finish ⟨some exec,raw⟩
    let next := step plan true s (.commit g close)
    ∃ i, s.log[i]? = some (.call k b) ∧
      next.log = s.log ++ [.result k b ⟨some exec,result⟩ [some i]] ∧
      (next.log[s.log.length]?.bind (payload h)) = some (row {h with id := b.id} result) ∧
      notifyBound b.name b.id obs ⟨some exec,result⟩ = List.replicate obs.length (exec,pack result) := by
  dsimp only
  obtain ⟨i,ref,block,origin⟩ := (journal_origin plan before actions).2 _ _ hc
  have same : b = cell.block := Option.some.inj (hb.symm.trans block)
  subst b
  have written := (ready_commit plan _ g _ cell ⟨some exec,raw⟩
    ⟨some exec,finish ⟨some exec,raw⟩⟩ (fun v => some {v with result := finish v}) hb hc ready rfl).1
  rw [ref] at written
  refine ⟨i,origin,written,?_,every_callback_same_invocation ..⟩
  rw [written]
  simp [payload]

/-- This cut is after finish has notified, while appending its batch row
has not published an event. The existing slot model represents a stopped
commit by none; an exception after publication would be a different cut. -/
theorem notified_before_append (plan : Nat → List Block) (s : State Bound) (g exec : Nat)
    (tool id : String) (obs : List (Json → Reaction)) (r : Record) :
    (step plan true s (.commit g (fun _ => none))).log = s.log ∧
    notifyBound tool id obs ⟨some exec,r⟩ = List.replicate obs.length (exec,pack r) := by
  constructor
  · simp only [step]
    split
    · rfl
    · split
      · rename_i b cell _ _
        cases cell.ready <;> rfl
      · rfl
  · exact every_callback_same_invocation ..

theorem synthetic_receipt_without_delivery (plan : Nat → List Block) (s : State Bound) (k : Key)
    (b : Block) (obs : List (Json → Reaction)) (hb : (plan k.1)[k.2]? = some b) :
    let v : Bound := ⟨none,decode ResultJournalFields.skipped⟩
    (step plan true s (.skip k v true)).log = (s.log ++ [.call k b]) ++ [.result k b v [some s.log.length]] ∧
      notifyBound b.name b.id obs v = [] :=
  ⟨skip_writes_pair plan s k b _ hb,rfl⟩

/-- Substituting the previous invocation's presentation cannot alter either
channel after the new contract and post/final hooks process the same value. -/
theorem foreign_success_both_channels (hist : ResultOwner.Marks) (object issuer current : Nat)
    (contract : ResultOwner.Contract) (a b : Record) (value : Json) (ca cb : Bool)
    (ha : a.status = .success value ca) (hb : b.status = .success value cb)
    (ctx : a.contexts = b.contexts) (owned : ResultOwner.owner object hist = some issuer) (ne : issuer ≠ current)
    (prior : List Json) (env : ToolCompletion.Environment) (c late started : Bool)
    (h : Header) (exec : Nat) (tool : String) (obs : List (Json → Reaction)) :
    let final := fun input => ResultOwner.final hist object current contract input prior env c late started
    (deliveries exec tool h.id obs (final a),row h (final a)) =
    (deliveries exec tool h.id obs (final b),row h (final b)) := by
  dsimp only
  rw [ResultOwner.foreign_presentation_independent hist object issuer current contract a b value ca cb
    ha hb ctx owned ne prior env c late started]

end HarnessSecurity.ResultJournal
