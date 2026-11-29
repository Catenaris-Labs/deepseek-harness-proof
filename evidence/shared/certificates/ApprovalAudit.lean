import Unit23
namespace ApprovalAuditCertificate
open Unit23
inductive Order | aabb | abab | abba | baab | baba | bbaa
inductive Cut | zero | one | two | three | four
def order : Order → List Bool
  | .aabb => [true,true,false,false] | .abab => [true,false,true,false]
  | .abba => [true,false,false,true] | .baab => [false,true,true,false]
  | .baba => [false,true,false,true] | .bbaa => [false,false,true,true]
def count : Cut → Nat | .zero => 0 | .one => 1 | .two => 2 | .three => 3 | .four => 4
def auditPrefix (o : Order) (c : Cut) (a b : Model.ReplyDecision) : List AuditEvent :=
  ((order o).take (count c)).foldl (fun log slot =>
    let id : Model.ApprovalId := ⟨if slot then "a" else "b"⟩
    log ++ [if asked id log then .decided id (.decided (if slot then a else b)) else .asked id]) []
def decisions (log : List AuditEvent) := log.filterMap fun
  | .decided id (.decided d) => some (id.raw,d)
  | _ => none
def expected (patched : Bool) (o : Order) (cut : Cut) (a b : Model.ReplyDecision) (twice : Bool) :=
  let log := auditPrefix o cut a b
  let first := restartAudit patched log
  [decisions log,decisions first] ++ (if twice then [decisions (restartAudit patched first)] else [])

/-- Prefixes the pending-approval fix is meant to change: one ask has no decision yet. -/
def trigger (o : Order) (c : Cut) : Bool :=
  let slots := (order o).take (count c)
  slots.count true == 1 || slots.count false == 1

set_option synthInstance.maxSize 1024 in
/-- Regression frame: the two restarts produce the same decisions exactly when no ask is pending. -/
theorem frame : ∀ (o : Order) (c : Cut) (a b : Model.ReplyDecision) (twice : Bool),
    (expected true o c a b twice = expected false o c a b twice ↔ trigger o c = false) := by
  intro o c a b twice
  cases o <;> cases c <;> cases a <;> cases b <;> cases twice <;> decide
end ApprovalAuditCertificate
