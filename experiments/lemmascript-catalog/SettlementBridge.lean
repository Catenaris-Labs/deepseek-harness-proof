import «SettlementProgram.types»
import Unit33

namespace DshSettlement
open Model

/-- The batch writer retains the start whose sequence was supplied at commit.
    Existing result bodies and their journal positions are arbitrary. -/
structure Commit where
  start : LoggedCall
  seq : Nat
  failed : Bool
  values : List String

def written (r : Commit) : LoggedResult :=
  ⟨r.seq, r.start.turn, r.start.step, [r.start.seq], ⟨r.start.id,r.failed,r.values⟩⟩

private def key (c : LoggedCall) := (c.turn, c.step, c.id)

def settles (c : LoggedCall) (r : Commit) :=
  Pure.resultMatches Pure.commitOp (decide (c.id = r.start.id)) c.turn r.start.turn c.step r.start.step

/-- These are two independently meaningful uniqueness conditions: journal
    sequences identify starts and each occurrence key identifies one start. -/
structure Starts (calls : List LoggedCall) : Prop where
  uniqueKey : ∀ a ∈ calls, ∀ b ∈ calls, key a = key b → a = b
  uniqueSeq : ∀ a ∈ calls, ∀ b ∈ calls, a.seq = b.seq → a = b

private theorem match_key (c : LoggedCall) (r : Commit) :
    settles c r = true ↔ key c = key r.start := by
  simp [settles, Pure.commitOp, Pure.resultMatches, key]
  tauto

private theorem match_source (all : List LoggedCall) (wf : Starts all)
    (c : LoggedCall) (hc : c ∈ all) (r : Commit) (hr : r.start ∈ all) :
    settles c r = decide ((written r).sources = [c.seq]) := by
  apply Bool.eq_iff_iff.mpr
  rw [match_key, decide_eq_true_eq]
  constructor
  · intro h
    rw [wf.uniqueKey c hc r.start hr h]
    rfl
  · intro h
    have eq : r.start.seq = c.seq := by simpa [written] using h
    exact congrArg key (wf.uniqueSeq c hc r.start hr eq.symm)

/-- Membership in the pending Map after result rows have been observed. For
    one open step with unique block IDs, delete leaves the order of the other
    keys unchanged. Input order is assistant declaration order. -/
def pending (c : LoggedCall) (known : List Commit) :=
  known.foldl (fun live row => live && !(settles c row)) true

private theorem live_iff (c : LoggedCall) (known : List Commit) (live : Bool) :
    known.foldl (fun p row => p && !(settles c row)) live = (live && !(known.any (settles c))) := by
  induction known generalizing live with
  | nil => simp
  | cons r rest ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    cases live <;> cases settles c r <;> cases rest.any (settles c) <;> rfl

private def unknownRow (next : Nat) (c : LoggedCall) : LoggedResult :=
  let reason := if Pure.startedRecoveryCode = "TOOL_OUTCOME_UNKNOWN" then "unknown" else "notStarted"
  ⟨next,c.turn,c.step,[c.seq],⟨c.id,true,[reason]⟩⟩

def recover (known : List Commit) (next : Nat) : List LoggedCall → List (RepairAction LoggedCall LoggedResult)
  | [] => []
  | c :: cs =>
    if pending c known then
      .appendResult (unknownRow next c) :: recover known (Pure.recoveryNext next).toNat cs
    else recover known next cs

private theorem agrees (all : List LoggedCall) (wf : Starts all) (known : List Commit)
    (writers : ∀ r ∈ known, r.start ∈ all) (calls : List LoggedCall)
    (inside : ∀ c ∈ calls, c ∈ all) (next : Nat) :
    recover known next calls = Unit33.plan (known.map written) next calls := by
  induction calls generalizing next with
  | nil => rfl
  | cons c cs ih =>
    have tail : ∀ a ∈ cs, a ∈ all := fun a ha => inside _ (List.mem_cons_of_mem _ ha)
    have same : known.any (settles c) = (known.map written).any (fun r => r.sources == [c.seq]) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
      constructor
      · rintro ⟨r,hr,hm⟩
        exact ⟨written r, ⟨r,hr,rfl⟩, of_decide_eq_true ((match_source all wf c (inside _ (by simp)) r (writers r hr)).symm.trans hm)⟩
      · rintro ⟨_,⟨r,hr,rfl⟩,hs⟩
        exact ⟨r,hr,(match_source all wf c (inside _ (by simp)) r (writers r hr)).trans (decide_eq_true hs)⟩
    rw [recover, Unit33.plan]
    simp only [pending, live_iff, Bool.true_and, same]
    cases (known.map written).any (fun r => r.sources == [c.seq]) <;>
      simp [unknownRow, Pure.startedRecoveryCode, Unit33.unknown, Model.missingToolResult, Pure.recoveryNext, ih tail]

/-- Select the active step, preserving the assistant's declaration order.
    Results from previous steps may carry a public call ID used again here. -/
def active (turn step : Nat) (declared : List LoggedCall) :=
  declared.filter (fun c => decide (c.turn = turn ∧ c.step = step))

theorem emitted_has_start (declared : List LoggedCall) (wf : Starts declared) (known : List Commit)
    (writers : ∀ r ∈ known, r.start ∈ declared) (turn step next : Nat) (r : LoggedResult)
    (emitted : .appendResult r ∈ recover known next (active turn step declared)) :
    ∃ c ∈ declared, c.turn = turn ∧ c.step = step ∧ r.sources = [c.seq] ∧ r.payload.id = c.id ∧
      ∀ old ∈ known.map written, old.sources ≠ [c.seq] := by
  have inside (c : LoggedCall) (h : c ∈ active turn step declared) : c ∈ declared :=
    (List.mem_filter.mp h).1
  rw [agrees declared wf known writers _ inside] at emitted
  obtain ⟨c,hc,rest⟩ := Unit33.every_planned_unknown_has_unsettled_source _ _ _ _ emitted
  have same := of_decide_eq_true (List.mem_filter.mp hc).2
  exact ⟨c,inside _ hc,same.1,same.2,rest⟩

end DshSettlement
