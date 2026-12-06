import Waterfall

namespace HarnessSecurity.ApprovalEffects
open ApprovalLifetime

abbrev Claim (α : Type) := String × ApprovalLifetime.Entry α

variable {α β : Type}

/-- Keep the actual captured registration and each observed effect of that invocation.
    Native invocations and destination results are neither truncated nor deduplicated. -/
def publications (claims : List (Claim α)) (dispatch : Claim α → Waterfall.Dispatch) (effects : Claim α → List β) :=
  claims.flatMap fun c =>
    (List.replicate (Waterfall.nativeCount (dispatch c)) c).flatMap fun body =>
      (effects body).map fun effect => (body,effect)

def stamps (claims : List (Claim α)) (dispatch : Claim α → Waterfall.Dispatch) (effects : Claim α → List β) :=
  (publications claims dispatch effects).map fun (c,_) => (c.1,c.2.epoch)

/-- Reorder the approved continuations before observing their effects.
    The host observations are indexed by the concrete invocation, so they may
    encode what each invocation saw in this particular execution. -/
theorem reordered_publications (first second : List (Claim α)) (dispatch : Claim α → Waterfall.Dispatch)
    (effects : Claim α → List β) (order : first.Perm second) :
    (publications first dispatch effects).Perm (publications second dispatch effects) :=
  order.flatMap (fun _ _ => List.Perm.refl _)

/-- For an observed effect, the matching approval is in the gateway
    history, dispatch reached its body, and that very body returned
    this receipt. Every such receipt appears even after reordering the claims. -/
theorem scheduled_receipt_iff (xs : List (Action α)) (table : Table α)
    (claims : List (Claim α)) (dispatch : Claim α → Waterfall.Dispatch) (effects : Claim α → List β)
    (order : claims.Perm (history xs table)) (c : Claim α) (a : β) :
    (c,a) ∈ publications claims dispatch effects ↔
      c ∈ history xs table ∧ Waterfall.nativeCount (dispatch c) = 1 ∧ a ∈ effects c := by
  rw [(reordered_publications _ _ dispatch effects order).mem_iff]
  constructor
  · intro seen
    obtain ⟨claim,member,bodies⟩ := List.mem_flatMap.mp seen
    have bound := Waterfall.native_count_le_one (dispatch claim)
    obtain ⟨body,invoked,effects⟩ := List.mem_flatMap.mp bodies
    obtain ⟨effect,written,eq⟩ := List.mem_map.mp effects
    cases eq
    obtain ⟨nonzero,rfl⟩ := List.mem_replicate.mp invoked
    exact ⟨member,by omega,written⟩
  · rintro ⟨member,entered,written⟩
    apply List.mem_flatMap.mpr
    refine ⟨c,member,List.mem_flatMap.mpr ⟨c,by simp [entered],?_⟩⟩
    exact List.mem_map.mpr ⟨a,written,rfl⟩

private theorem stamps_sublist (claims : List (Claim α)) (dispatch : Claim α → Waterfall.Dispatch)
    (effects : Claim α → List β) (oneEffect : ∀ c, (effects c).length ≤ 1) :
    (stamps claims dispatch effects).Sublist (claims.map fun c => (c.1,c.2.epoch)) := by
  induction claims with
  | nil => simp [stamps,publications]
  | cons c cs ih =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Waterfall.native_count_le_one (dispatch c)) with zero | one
    · simpa [stamps,publications,zero] using ih.cons (c.1,c.2.epoch)
    · have bound := oneEffect c
      cases w : effects c with
      | nil => simpa [stamps,publications,one,w] using ih.cons (c.1,c.2.epoch)
      | cons a tail =>
        have empty : tail = [] := by simpa [w] using bound
        simpa [stamps,publications,one,w,empty] using ih.cons_cons (c.1,c.2.epoch)

/-- Any ordering of completed destination publications has distinct approval
    lifetimes, including when one wire ID is registered several times. -/
theorem one_publication_per_approval (xs : List (Action α)) (table : Table α)
    (dispatch : Claim α → Waterfall.Dispatch) (effects : Claim α → List β) (oneEffect : ∀ c, (effects c).length ≤ 1) (actual : List (String × Nat))
    (schedule : actual.Perm (stamps (history xs table) dispatch effects)) : actual.Nodup :=
  reordered_body_schedule_safe xs table _ actual (stamps_sublist _ dispatch effects oneEffect) schedule

/-- Claim scheduling can permute whole executions before the host reports any
    receipts. The successful calls computed from that schedule still have
    distinct registration identities. -/
theorem scheduled_approvals_unique (xs : List (Action α)) (table : Table α)
    (claims : List (Claim α)) (dispatch : Claim α → Waterfall.Dispatch) (effects : Claim α → List β) (oneEffect : ∀ c, (effects c).length ≤ 1)
    (order : claims.Perm (history xs table)) : (stamps claims dispatch effects).Nodup :=
  one_publication_per_approval xs table dispatch effects oneEffect _
    ((reordered_publications _ _ dispatch effects order).map
      (fun row : Claim α × β => (row.1.1,row.1.2.epoch)))

end HarnessSecurity.ApprovalEffects
