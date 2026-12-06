import PermissionTranslation
import ApprovalBinding

namespace HarnessSecurity.StockToolFields
open BranchSemantics PermissionTranslation

/-- Field values can label JS references or carry immutable values. Absence is
    distinct from every label. Keys are the own fields on the ready frame. -/
abbrev Fields (α : Type) := String → Option α

/-- Field writes performed by the timeout listener before next, then by the
    native callback before lookup. The checkpoint listener issues no writes. -/
def atTimeout (f : Fields α) (budget : Bool) (deadline : α) : Fields α := fun k =>
  if Pure.wfDeadlineWrites k budget then some deadline else f k

def atBody (f : Fields α) (budget : Bool) (deadline fused : α) : Fields α := fun k =>
  if Pure.wfNativeWrites k then some fused else atTimeout f budget deadline k

theorem body_fields (f : Fields α) (budget : Bool) (deadline fused : α) (k : String) :
    atBody f budget deadline fused k = if k = "signal" then some fused else f k := by
  by_cases sig : k = "signal" <;> simp [atBody,atTimeout,Pure.wfNativeWrites,Pure.wfDeadlineWrites,sig]

theorem before_fusion (f : Fields α) (budget : Bool) (deadline : α) :
    atTimeout f budget deadline "signal" = if budget then some deadline else f "signal" := by
  cases budget <;> rfl

/-- Effects on the execution object outside the two listener bodies. This
    includes writes while an approval is outstanding. A none value deletes
    a field. Keep the order of writes to the same key. -/
abbrev Edit (α : Type) := String × Option α

def applyEdits (f : Fields α) (edits : List (Edit α)) : Fields α :=
  edits.foldl (fun fields (key,value) k => if k = key then value else fields k) f

theorem latest_field_write (f : Fields α) (edits : List (Edit α)) (k : String) :
    applyEdits f edits k =
      ((edits.reverse.find? (fun edit => edit.1 == k)).map Prod.snd).getD (f k) := by
  induction edits using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs edit ih =>
    rcases edit with ⟨key,value⟩
    by_cases same : k = key
    · subst key
      simp [applyEdits,List.foldl_append]
    · have different : key ≠ k := Ne.symm same
      simpa [applyEdits,List.foldl_append,same,different] using ih

structure Use (α : Type) where
  name : Option α
  agent : Option α
  nested : Bool
  toolSet : Option α
  args : Option α
  deriving BEq, DecidableEq

/-- Use values read by the actual resolveExecution and tool.execute sites. -/
def operands (fields : Fields α) : Use α :=
  ⟨fields (Pure.wfFieldAt "lookup.name"),fields (Pure.wfFieldAt "lookup.agent"),
   (fields (Pure.wfFieldAt "lookup.parent")).isSome,fields (Pure.wfFieldAt "lookup.toolSet"),
   fields (Pure.wfFieldAt "execute.args")⟩

/-- Include the structured ask's name and agent along with the locally held
    parent, tool-set reference, and detached arguments at the same time. -/
def capturedUse (fields : Fields α) : Use α :=
  ⟨fields (Pure.wfFieldAt "request.toolName"),fields (Pure.wfFieldAt "request.agent"),
   (fields "parent").isSome,fields "toolSet",fields "arguments"⟩

theorem stock_preserves_use (fields : Fields α) (budget : Bool) (deadline fused : α) :
    operands (atBody fields budget deadline fused) = capturedUse fields := by
  simp [operands,capturedUse,body_fields,Pure.wfFieldAt]

/-- Exact matching condition for writes outside the stock wrappers. The source
    uses parent presence at lookup; the other four inputs retain their values. -/
theorem matches_after_edits_iff (fields : Fields α) (edits : List (Edit α)) (budget : Bool)
    (deadline fused : α) :
    operands (atBody (applyEdits fields edits) budget deadline fused) = capturedUse fields ↔
      (∀ k ∈ ["name","agent","toolSet","arguments"], applyEdits fields edits k = fields k) ∧
      ((applyEdits fields edits "parent").isSome = (fields "parent").isSome) := by
  rw [stock_preserves_use]
  simp [capturedUse,Pure.wfFieldAt]
  tauto

/-- Attach the actual argument and resolution operands to an admitted stock
    dispatch. Host reads and scheduler transitions have the same meaning as
    in stock_entry_iff. The field trace starts when the ask reads its frame. -/
def deliver (entry : Option (String × Reads)) (fields : Fields α) (edits : List (Edit α))
    (budget : Bool) (deadline fused : α) :=
  entry.map fun (ref,log) => (ref,log,operands (atBody (applyEdits fields edits) budget deadline fused))

/-- On the selected stock chain the checkpoint reads the effective agent
    and parent fields. Nested and agent-less executions skip that checkpoint. -/
def withStockFields (ref : String) (read : String → Read S) (initial : S) (advance : S → S)
    (schedulerOK order lookup budget deadlineOK checkpointAbort : Bool) (flush : Checkpoint.Status)
    (fields : Fields α) (edits : List (Edit α)) (deadline fused : α) :=
  let f := applyEdits fields edits
  let chain := Waterfall.bundled "dispatch" order (Waterfall.timeoutNext lookup budget deadlineOK)
    (Checkpoint.toolNext (f "agent").isSome (f "parent").isSome checkpointAbort flush) false true
  let entered := scheduledNativeEntry ref read initial advance schedulerOK
    (Waterfall.selected chain.hasFilter chain.hooks) chain.attempts
  deliver entered fields edits budget deadline fused

private theorem reaches (order timeoutPass checkpointPass : Bool) :
    let chain := Waterfall.bundled "dispatch" order timeoutPass checkpointPass false true
    Waterfall.Event.inner ∈ (Waterfall.run (Waterfall.selected chain.hasFilter chain.hooks) chain.attempts).2 ↔
      timeoutPass = true ∧ checkpointPass = true := by
  cases order <;> cases timeoutPass <;> cases checkpointPass <;> decide

theorem admitted_payload_iff (ref target : String) (read : String → Read S) (initial : S) (advance : S → S)
    (schedulerOK order lookup budget deadlineOK checkpointAbort : Bool) (flush : Checkpoint.Status)
    (fields : Fields α) (edits : List (Edit α)) (deadline fused : α) (seen : Reads) (used : Use α) :
    withStockFields ref read initial advance schedulerOK order lookup budget deadlineOK checkpointAbort flush
      fields edits deadline fused = some (target,seen,used) ↔
    let f := applyEdits fields edits
    used = capturedUse f ∧ target = ref ∧ schedulerOK = true ∧
      ((lookup = true ∧ (budget = false ∨ deadlineOK = true)) ∧
        ((f "agent").isSome = false ∨ (f "parent").isSome = true ∨ (flush = .ok ∧ checkpointAbort = false))) ∧
      ∃ past state log finalState,
        PermissionBranchAST.dshAfterResolution.eval (logged (read ref)) ([],initial) = ((past,state),some "dispatch") ∧
        PermissionBranchAST.dshNativeEntry.eval (logged (read ref)) (past,advance state) = ((log,finalState),some true) ∧
        seen = log.reverse := by
  let f := applyEdits fields edits
  let timeoutPass := Waterfall.timeoutNext lookup budget deadlineOK
  let checkpointPass := Checkpoint.toolNext (f "agent").isSome (f "parent").isSome checkpointAbort flush
  let chain := Waterfall.bundled "dispatch" order timeoutPass checkpointPass false true
  let hooks := Waterfall.selected chain.hasFilter chain.hooks
  let entered := scheduledNativeEntry ref read initial advance schedulerOK hooks chain.attempts
  have unpack : deliver entered fields edits budget deadline fused = some (target,seen,used) ↔
      used = capturedUse f ∧ entered = some (target,seen) := by
    cases h : entered with
    | none => simp [deliver]
    | some pair =>
      rcases pair with ⟨id,log⟩
      simp [deliver,stock_preserves_use,f]
      tauto
  have timed : timeoutPass = true ↔ lookup = true ∧ (budget = false ∨ deadlineOK = true) := by
    simp [timeoutPass,Waterfall.timeoutNext,Pure.wfNoDeadline]
  have checkpoint : checkpointPass = true ↔
      (f "agent").isSome = false ∨ (f "parent").isSome = true ∨ (flush = .ok ∧ checkpointAbort = false) := by
    simp [checkpointPass,Checkpoint.toolNext,Pure.skipToolCheckpoint,or_assoc]
  have hit : Waterfall.Event.inner ∈ (Waterfall.run hooks chain.attempts).2 ↔
      timeoutPass = true ∧ checkpointPass = true := reaches order timeoutPass checkpointPass
  exact unpack.trans (and_congr Iff.rfl ((scheduled_entry_iff ..).trans
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (hit.trans (and_congr timed checkpoint)) Iff.rfl)))))

/-- A top-level captured execution with an installed tool and a completed
    approval supplying an effective allow decision. Arguments are labels for
    successful snapshots. The fixture may use canonical JSON text as a label. -/
def permittedArguments (c : ApprovalBinding.Capture String) (order budget : Bool) : Option String :=
  let fields : Fields String := fun
    | "name" => some c.tool | "agent" => some c.agent | "arguments" => some c.args
    | "callId" => some c.callId | "signal" => some c.signal | _ => none
  let read : String → Read Unit := fun _ => pureRead (fun k => k == "allow" || k == "found")
  (withStockFields "ready" read () id true order true budget true false .ok fields [] "deadline" "fused").bind (fun (_,_,use) => use.args)

theorem permitted_arguments_exact (c : ApprovalBinding.Capture String) (order budget : Bool) :
    permittedArguments c order budget = some c.args := by
  cases order <;> cases budget <;> rfl

/-- Even on the successful stock route, no decoder of just the Host request,
    Web request and asked record can identify the exact delivered argument for
    all snapshots when the visible presentation and identities are fixed. -/
theorem no_transcript_decoder_for_delivered_arguments (c : ApprovalBinding.Capture String)
    (ticket : String) (reasons : ApprovalBinding.Reasons) (x y : String) (different : x ≠ y)
    (order budget : Bool) (decode : Array String → Array String → Array String → String) :
    ¬ ∀ args : String, let captured := {c with args}
      some (decode (ApprovalBinding.host captured reasons) (ApprovalBinding.wire captured reasons)
        (ApprovalBinding.audit ticket captured reasons)) = permittedArguments captured order budget := by
  intro reconstruct
  apply ApprovalBinding.no_argument_decoder c ticket reasons x y different decode
  intro args
  simpa only [permitted_arguments_exact,Option.some.injEq] using reconstruct args

end HarnessSecurity.StockToolFields
