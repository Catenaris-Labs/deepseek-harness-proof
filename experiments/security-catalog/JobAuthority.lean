import WebPresetAuthority
import JobSource

namespace HarnessSecurity.JobAuthority
open JobSource

structure Job where
  owner : Option String
  cancel : Nat
  status : String
  deriving DecidableEq

structure Call where
  caller : Option String
  id : String
  reason : Option String

structure Cancellation where
  key : String
  handler : Nat
  reason : Option String
  deriving DecidableEq, BEq

/-- Stop at the actual producer callback invocation. Later failure, a
    concurrent asynchronous settlement, and result formatting do not retract it. -/
def issue (table : String → Option Job) (call : Call) : Option Cancellation := do
  if call.id.isEmpty then none else
    let job ← table call.id
    if visible job.owner call.caller && !terminal job.status then
      some ⟨call.id, job.cancel, call.reason⟩
    else none

def dispatch (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (selectedStockKill : Bool) (table : String → Option Job) (call : Call) :=
  if Approval.admitsBody gate q st && selectedStockKill then issue table call else none

theorem callback_iff (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (stock : Bool) (table : String → Option Job) (c : Call) (request : Cancellation) :
    dispatch gate q st stock table c = some request ↔
      (gate = "allow" ∨ gate = "ask" ∧ Approval.accepted q) ∧ Approval.runnable st ∧
      stock = true ∧ c.id.isEmpty = false ∧ ∃ job, table c.id = some job ∧
      (job.owner = none ∨ job.owner = c.caller) ∧ terminal job.status = false ∧
      request = ⟨c.id, job.cancel, c.reason⟩ := by
  have access (o a : Option String) : visible o a = true ↔ o = none ∨ o = a := by
    cases o <;> cases a <;> simp [visible]
  have run : issue table c = some request ↔ c.id.isEmpty = false ∧
      ∃ job, table c.id = some job ∧ (job.owner = none ∨ job.owner = c.caller) ∧ terminal job.status = false ∧
        request = ⟨c.id, job.cancel, c.reason⟩ := by
    cases empty : c.id.isEmpty with
    | true => simp [issue, empty]
    | false =>
      cases found : table c.id with
      | none => simp [issue, empty, found]
      | some job =>
        by_cases allowed : job.owner = none ∨ job.owner = c.caller
        · have vis := (access _ _).mpr allowed
          cases done : terminal job.status <;> simp [issue, empty, found, vis, done, allowed]
          grind
        · have vis : visible job.owner c.caller = false := by
            cases h : visible job.owner c.caller with
            | false => rfl
            | true => exact False.elim (allowed ((access ..).mp h))
          simp [issue, empty, found, vis, allowed]
  have combine : dispatch gate q st stock table c = some request ↔
      Approval.admitsBody gate q st = true ∧ stock = true ∧ issue table c = some request := by
    cases h : Approval.admitsBody gate q st <;> cases stock <;> simp [dispatch, h]
  rw [combine, Approval.tool_body_iff, run]
  simp only [and_assoc]

theorem foreign_job (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (stock : Bool) (table : String → Option Job) (c : Call) (j : Job) (owner : String)
    (found : table c.id = some j) (owned : j.owner = some owner) (foreign : c.caller ≠ some owner) :
    dispatch gate q st stock table c = none := by
  cases issued : dispatch gate q st stock table c with
  | none => rfl
  | some req =>
    obtain ⟨_, _, _, _, a, hit, visibleOwner, _, _⟩ := (callback_iff ..).mp issued
    have same := Option.some.inj (found.symm.trans hit)
    subst a
    simp_all

theorem preset_scope (preset : String) (windows profileContext : Bool) (stock : preset ∈ WebPresetRows.presetIds) :
    "@deepseek-ai/dsh-tool-jobs" ∈ WebPresetAuthority.providers preset windows profileContext ↔
      preset = "standard" ∨ preset = "ptc" ∨ preset = "cordis" := by
  simp [WebPresetRows.presetIds] at stock
  rcases stock with rfl | rfl | rfl | rfl <;> cases windows <;> cases profileContext <;> decide

/-- The frame passed to the stock wrapper uses the slot's name. The resolver
    and decoder are observations at lookup and body execution respectively. -/
def modelBatch (preset : String) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (resolvesStock : String → Bool) (frame : ExecutorEntry.Call → Call) (table : String → Option Job) := do
  let _ ← ExecutorEntry.rootBody (ExecutorEntry.stock preset scope native ptc) [actor, scope] calls i gate q st
  let slot ← calls[i]?
  if slot.name == "job_kill" && resolvesStock slot.name then issue table (frame slot) else none

theorem model_callback (preset : String) (actor scope native ptc : Nat) (calls : List ExecutorEntry.Call)
    (i : Nat) (gate : String) (q : Approval.Question) (st : Approval.Stages)
    (resolvesStock : String → Bool) (frame : ExecutorEntry.Call → Call) (table : String → Option Job)
    (req : Cancellation)
    (issued : modelBatch preset actor scope native ptc calls i gate q st resolvesStock frame table = some req) :
    (calls.map ExecutorEntry.Call.id).Nodup ∧ preset ≠ "ptc" ∧
    ∃ slot, calls[i]? = some slot ∧ slot.name = "job_kill" ∧ resolvesStock slot.name = true ∧
      dispatch gate q st true table (frame slot) = some req := by
  obtain ⟨inst, body, rest⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨slot, pos, resource⟩ := Option.bind_eq_some_iff.mp rest
  change (if slot.name == "job_kill" && resolvesStock slot.name then issue table (frame slot) else none) = some req at resource
  split at resource
  next test =>
    have both : slot.name = "job_kill" ∧ resolvesStock slot.name = true := by simpa using test
    obtain ⟨name, stock⟩ := both
    obtain ⟨unique, selected, ⟨c, cpos, top⟩, auth, run⟩ :=
      ExecutorEntry.stock_body_authorized _ _ _ _ _ _ _ _ _ _ _ body
    have same := Option.some.inj (pos.symm.trans cpos)
    subst c
    have admitted := (Approval.tool_body_iff gate q st).mpr ⟨auth, run⟩
    refine ⟨unique, ?_, slot, pos, name, stock, by simpa [dispatch, admitted] using resource⟩
    intro isPtc
    subst preset
    simp at selected
    subst inst
    simp [name] at top
  next => contradiction

end HarnessSecurity.JobAuthority
