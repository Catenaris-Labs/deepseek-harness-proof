import Waterfall
import PermissionBranchAST
import PermissionProof
import «PiToolPolicyProgram.types»
import «PiQueueProgram.types»

namespace HarnessSecurity.PermissionTranslation
open BranchSemantics PermissionBranchAST

def evalTotal (p : Source α) (f : String → Bool) :=
  (p.compile.eval (pureRead f) ()).2

/-- Two reads of the caller signal have separate times. The original guard
    short-circuits before looking at approvalCancelled when the caller is live. -/
def dshInputs (decision : String) (guardDenied callerAtAsk approvalCancelled callerLate : Bool) :
    String → Bool
  | "cancel" => decide (decision = "cancel")
  | "allow" => decide (decision = "allow")
  | "guardDenied" => guardDenied
  | "callerAtAsk" => callerAtAsk
  | "approvalCancelled" => approvalCancelled
  | "callerLate" => callerLate
  | _ => false

def effective (gate approval : String) :=
  if (evalTotal chooseApproval (fun _ => decide (gate = "ask"))).getD false then approval else gate

theorem effective_agrees (gate approval : String) :
    effective gate approval = Pure.dshEffective gate approval := by
  by_cases h : gate = "ask" <;>
    simp [effective,evalTotal,chooseApproval,Source.compile,Guard.compile,Tree.eval,pureRead,
      resume,Pure.dshEffective,h]

theorem dsh_prepare_agrees (decision : String) (denied caller approval late : Bool) :
    evalTotal dshAfterResolution (dshInputs decision denied caller approval late) =
      some (Pure.dshPrepare decision denied (caller && approval) late) := by
  by_cases c : decision = "cancel" <;> by_cases a : decision = "allow" <;>
    cases denied <;> cases caller <;> cases approval <;> cases late <;>
    simp [evalTotal,dshAfterResolution,Source.compile,Guard.compile,Tree.eval,pureRead,
      dshInputs,BranchSemantics.resume,Pure.dshPrepare,c,a]

theorem pi_after_hook_agrees (blocked aborted : Bool) :
    evalTotal piAfterHook (fun k => if k = "aborted" then aborted else blocked) =
      some (Pure.piAfterHook blocked aborted) := by
  cases blocked <;> cases aborted <;> rfl

theorem pi_queue_agrees (held global tool : Bool) :
    evalTotal piQueue (fun k => if k = "held" then held else if k = "global" then global else tool) =
      some (Pure.queueExclusive held global tool) := by
  cases held <;> cases global <;> cases tool <;> rfl

theorem pi_handler_agrees (truthy blocked : Bool) :
    evalTotal piHandler (fun k => if k = "truthy" then truthy else blocked) =
      some (Pure.policyHandlerStage truthy blocked) := by
  cases truthy <;> cases blocked <;> rfl

theorem caught_tags_agree (read : Read S) (state : S) :
    dshCatch.compile.eval read state = (state,some Pure.dshFailure) ∧
    piCatch.compile.eval read state = (state,some Pure.piFailure) := ⟨rfl,rfl⟩

/-- P1 at the native dispatch gate, with the preparation verdict supplied by
    the independent source tree. Oracle reads finish normally and payload
    construction either succeeds or is classified by the existing catch. -/
theorem source_denial_stops_body (gate approval : String) (guardDenied caller cancelled late caught
    delegated aborted found : Bool)
    (denied : gate = "deny" ∨ (gate = "ask" ∧ approval = "deny") ∨
      (Pure.dshEffective gate approval = "allow" ∧ guardDenied = true)) :
    let f := dshInputs (effective gate approval) guardDenied caller cancelled late
    let tag := evalTotal (if caught then dshCatch else dshAfterResolution) f
    ((tag.map Pure.dshDispatch).getD false && Pure.dshNativeBody delegated aborted found) = false := by
  simp only [effective_agrees]
  have stopped := PermissionEntry.dsh_denial_stops_body gate approval guardDenied
    (caller && cancelled) late caught delegated aborted found denied
  cases caught with
  | false => simpa only [PermissionEntry.dshMayEnter,PermissionEntry.dshMayDispatch,Bool.false_eq_true,ite_false,dsh_prepare_agrees,Option.map_some,
      Option.getD_some] using stopped
  | true => exact stopped

/-- The source post-hook tag blocks every modeled Pi scheduler, including
    cancellation or a caught exception. Its signal sample comes before block. -/
theorem pi_source_veto (route : PermissionEntry.PiRoute) (aborted caught late : Bool) :
    let tag := evalTotal (if caught then piCatch else piAfterHook)
      (fun k => if k = "aborted" then aborted else true)
    (tag.map (fun kind => match route with
      | .serial => Pure.piSerial kind
      | .parallel => Pure.piParallel kind late
      | .direct => Pure.piDirect kind)).getD false = false := by
  cases caught <;> cases route <;> cases aborted <;> rfl

/-- With arbitrary changing or throwing reads, both paths to a DSH dispatch
    check allow, guards and final cancellation. Only the first path reads the
    approval flag, because the caller was observed cancelled at that time. -/
theorem dsh_dispatch_reads (read : Read S) (s finalState : S) (seen : Reads)
    (ran : dshAfterResolution.eval (logged read) ([],s) = ((seen,finalState),some "dispatch")) :
    let tail : Reads := [("cancel",false),("allow",true),("guardDenied",false),("callerLate",false)]
    seen.reverse = [("callerAtAsk",true),("approvalCancelled",false)] ++ tail ∨
    seen.reverse = ("callerAtAsk",false) :: tail := by
  rw [← compile_correct] at ran
  obtain ⟨path,member,eq⟩ := successful_reads _ _ _ _ _ _ _ ran
  have ordered : seen.reverse = path := by simp [eq]
  rw [ordered]
  exact (show _ from List.mem_cons.mp member).elim Or.inl
    (fun h => Or.inr (List.mem_singleton.mp h))

/-- The delegate has reached the native callback. On total observations the
    source projection also accounts for a missing registry cancellation state. -/
theorem dsh_native_entry_agrees (missing aborted found : Bool) :
    evalTotal dshNativeEntry (fun k => if k = "missingState" then missing else
      if k = "aborted" then aborted else found) =
      some (!missing && Pure.dshNativeBody true aborted found) := by
  cases missing <;> cases aborted <;> cases found <;> rfl

/-- Even when observations change state or fail, entry requires these three
    successful observations, in order, after any earlier preparation log. -/
theorem dsh_native_entry_reads (read : Read S) (s finalState : S) (before seen : Reads)
    (ran : dshNativeEntry.eval (logged read) (before,s) = ((seen,finalState),some true)) :
    seen.reverse = before.reverse ++ [("missingState",false),("aborted",false),("found",true)] := by
  rw [← compile_correct] at ran
  obtain ⟨path,member,eq⟩ := successful_reads _ _ _ _ _ _ _ ran
  have onlyPath : path = [("missingState",false),("aborted",false),("found",true)] :=
    List.mem_singleton.mp member
  simp [eq,onlyPath]

/-- On a delegated callback for the same prepared call, the two projections
    compose. The middleware may change the reader state before the callback. -/
theorem dsh_prepared_native_entry_reads (read : Read S) (start afterPrepare atCallback finalState : S)
    (prepared seen : Reads)
    (prep : dshAfterResolution.eval (logged read) ([],start) = ((prepared,afterPrepare),some "dispatch"))
    (body : dshNativeEntry.eval (logged read) (prepared,atCallback) = ((seen,finalState),some true)) :
    let checks : Reads := [("cancel",false),("allow",true),("guardDenied",false),("callerLate",false),
      ("missingState",false),("aborted",false),("found",true)]
    seen.reverse = [("callerAtAsk",true),("approvalCancelled",false)] ++ checks ∨
    seen.reverse = ("callerAtAsk",false) :: checks := by
  rw [dsh_native_entry_reads _ _ _ _ _ body]
  rcases dsh_dispatch_reads _ _ _ _ prep with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

/-- Follow one ready execution from the end of gate resolution through the
    scheduler and one Cordis invocation. Strings are opaque labels for heap
    identities. The read function can inspect mutable state at each label.
    advance accounts for scheduler and listener effects before the callback. -/
def scheduledNativeEntry (ref : String) (read : String → Read S) (initial : S)
    (advance : S → S) (schedulerOK : Bool) (hooks : List String) (attempts : List Nat) :
    Option (String × Reads) := do
  let ((prepared, state), tag) := dshAfterResolution.eval (logged (read ref)) ([], initial)
  let kind ← tag
  guard (schedulerOK && Pure.wfDispatchArm kind)
  guard ((Waterfall.run hooks attempts).2.contains .inner)
  let target := Pure.wfBodyExecution ref
  let ((seen, _), entered) := dshNativeEntry.eval (logged (read target)) (prepared, advance state)
  guard ((← entered) == true)
  return (target, seen.reverse)

/-- Exact characterization at the original Cordis inner continuation. Refs
    identify objects, including when two calls have equal public arguments. -/
theorem scheduled_entry_iff (ref target : String) (read : String → Read S) (initial : S)
    (advance : S → S) (schedulerOK : Bool) (hooks : List String) (attempts : List Nat) (seen : Reads) :
    scheduledNativeEntry ref read initial advance schedulerOK hooks attempts = some (target,seen) ↔
    target = ref ∧ schedulerOK = true ∧ Waterfall.Event.inner ∈ (Waterfall.run hooks attempts).2 ∧
    ∃ past state log finalState,
      dshAfterResolution.eval (logged (read ref)) ([],initial) = ((past,state),some "dispatch") ∧
      dshNativeEntry.eval (logged (read ref)) (past,advance state) = ((log,finalState),some true) ∧
      seen = log.reverse := by
  constructor
  · intro entry
    unfold scheduledNativeEntry at entry
    rcases prep : dshAfterResolution.eval (logged (read ref)) ([],initial) with ⟨⟨past,state⟩,tag⟩
    rw [prep] at entry
    cases tag with
    | none => contradiction
    | some kind =>
      by_cases ok : schedulerOK = true ∧ kind = "dispatch"
      · obtain ⟨rfl,rfl⟩ := ok
        by_cases reached : Waterfall.Event.inner ∈ (Waterfall.run hooks attempts).2
        · rcases native : dshNativeEntry.eval (logged (read ref)) (past,advance state) with
            ⟨⟨log,finalState⟩,result⟩
          cases result with
          | none => simp [Pure.wfBodyExecution,Pure.wfDispatchArm,reached,native,guard] at entry
          | some entered =>
            cases entered <;> simp [Pure.wfBodyExecution,Pure.wfDispatchArm,reached,native,guard] at entry
            obtain ⟨rfl,rfl⟩ := entry
            exact ⟨rfl,rfl,reached,past,state,log,finalState,rfl,native,rfl⟩
        · simp [Pure.wfDispatchArm,reached,guard] at entry
      · simp [Pure.wfDispatchArm,ok,guard] at entry
  · rintro ⟨rfl,rfl,reached,past,state,log,finalState,prep,native,rfl⟩
    simp [scheduledNativeEntry,prep,reached,Pure.wfDispatchArm,Pure.wfBodyExecution,native,guard]

theorem scheduled_entry_evidence (ref target : String) (read : String → Read S) (initial : S)
    (advance : S → S) (schedulerOK : Bool) (hooks : List String) (attempts : List Nat)
    (seen : Reads)
    (entry : scheduledNativeEntry ref read initial advance schedulerOK hooks attempts = some (target,seen)) :
    let checks : Reads := [("cancel",false),("allow",true),("guardDenied",false),("callerLate",false),
      ("missingState",false),("aborted",false),("found",true)]
    target = ref ∧ schedulerOK = true ∧ Waterfall.innerCount (Waterfall.run hooks attempts).2 = 1 ∧
      (seen = [("callerAtAsk",true),("approvalCancelled",false)] ++ checks ∨
       seen = ("callerAtAsk",false) :: checks) := by
  obtain ⟨rfl,ok,reached,past,state,log,finalState,prep,native,rfl⟩ :=
    (scheduled_entry_iff ..).mp entry
  have positive : 0 < Waterfall.innerCount (Waterfall.run hooks attempts).2 := List.count_pos_iff.mpr reached
  have bound := Waterfall.inner_at_most_once hooks attempts
  exact ⟨rfl,ok,by omega,dsh_prepared_native_entry_reads _ _ _ _ _ _ _ prep native⟩

/-- Top-level stock tool execution with an agent, the timeout and checkpoint
    listeners, and the original inner callback selected by event resolution. -/
def stockChain (order lookup budget deadline checkpointAbort : Bool) (flush : Checkpoint.Status) :=
  Waterfall.bundled "dispatch" order (Waterfall.timeoutNext lookup budget deadline)
    (Checkpoint.toolNext true false checkpointAbort flush) false true

def stockNativeEntry (ref : String) (read : String → Read S) (initial : S) (advance : S → S)
    (schedulerOK order lookup budget deadline checkpointAbort : Bool) (flush : Checkpoint.Status) :=
  let chain := stockChain order lookup budget deadline checkpointAbort flush
  scheduledNativeEntry ref read initial advance schedulerOK (Waterfall.selected chain.hasFilter chain.hooks) chain.attempts

theorem stock_entry_iff (ref target : String) (read : String → Read S) (initial : S) (advance : S → S)
    (schedulerOK order lookup budget deadline checkpointAbort : Bool) (flush : Checkpoint.Status) (seen : Reads) :
    stockNativeEntry ref read initial advance schedulerOK order lookup budget deadline checkpointAbort flush =
      some (target,seen) ↔
    target = ref ∧ schedulerOK = true ∧ (lookup = true ∧ (budget = false ∨ deadline = true) ∧
      flush = .ok ∧ checkpointAbort = false) ∧
    ∃ past state log finalState,
      dshAfterResolution.eval (logged (read ref)) ([],initial) = ((past,state),some "dispatch") ∧
      dshNativeEntry.eval (logged (read ref)) (past,advance state) = ((log,finalState),some true) ∧
      seen = log.reverse := by
  let chain := stockChain order lookup budget deadline checkpointAbort flush
  let events := (Waterfall.run (Waterfall.selected chain.hasFilter chain.hooks) chain.attempts).2
  have bound : Waterfall.innerCount events ≤ 1 := Waterfall.inner_at_most_once ..
  have hit : Waterfall.Event.inner ∈ events ↔ Waterfall.innerCount events = 1 := by
    change _ ↔ events.count .inner = 1
    change events.count .inner ≤ 1 at bound
    rw [← List.count_pos_iff]
    omega
  have stock := Waterfall.top_level_bundled_entry_iff "dispatch" order lookup budget deadline checkpointAbort false true flush
  change Waterfall.innerCount events = 1 ↔ _ at stock
  simp only [true_and,and_true] at stock
  unfold stockNativeEntry
  rw [scheduled_entry_iff]
  change (_ ∧ _ ∧ Waterfall.Event.inner ∈ events ∧ _) ↔ _
  rw [hit,stock]

theorem pi_prepared_reads (read : Read S) (s finalState : S) (seen : Reads)
    (ran : piAfterHook.eval (logged read) ([],s) = ((seen,finalState),some "prepared")) :
    seen.reverse = [("aborted",false),("blocked",false)] := by
  rw [← compile_correct] at ran
  obtain ⟨path,member,eq⟩ := successful_reads _ _ _ _ _ _ _ ran
  have onlyPath : path = [("aborted",false),("blocked",false)] := List.mem_singleton.mp member
  simp [eq,onlyPath]

end HarnessSecurity.PermissionTranslation
