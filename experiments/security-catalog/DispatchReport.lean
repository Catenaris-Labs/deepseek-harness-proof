import DispatchSignals
import ToolCompletion
import «DispatchReportProgram.types»

namespace HarnessSecurity.DispatchReport
open Lean Pure ToolCompletion

/-- JS observations made while classifying the thrown value. A failed read
inside the try/catch makes the uncompleted comparison false. fault carries
the independently rendered message and the fallback errorInfo read. -/
structure Raised where
  fault : Fault
  classified : Bool
  sameReason : Bool
  errorInstance : Bool
  abortName : Bool

def recognized (e : Raised) := drRecognized e.classified e.sameReason e.errorInstance e.abortName

def abortInfo (started : Bool) : Json :=
  Json.mkObj [("name", toJson "AbortError"), ("code", toJson (drCode started))]

def asAbort (e : Raised) (started : Bool) : Record :=
  thrown {e.fault with info := some (abortInfo started)}

def nativeCatch (aborted : Bool) (e : Raised) : Record :=
  if drNative aborted (recognized e) then asAbort e true else thrown e.fault

def outerCatch (caller started : Bool) (e : Raised) : Record :=
  if drKeepOuter caller (recognized e) then thrown e.fault else asAbort e started

/-- Native catch samples the dispatch-scoped fused signal. An outer catch
samples only the original caller signal at its own (possibly later) boundary. -/
def nativeAfter {α : Type} (caller : Option α) (w : DispatchSignals.Wrapper α)
    (events : List α) (e : Raised) :=
  nativeCatch (DispatchSignals.deliver (DispatchSignals.initial caller w) events).isSome e

inductive Around
  | returned (normalized : Record)
  | raised (e : Raised)

def dispatch (caller started : Bool) : Around → Bool × Record
  | .raised e => (false, outerCatch caller started e)
  | .returned r => (true, if drReplace caller (isFailure r) then cancelled started r else r)

def finishReport (env : ToolCompletion.Environment) (callerAtDispatch callerAtComplete started : Bool)
    (around : Around) :=
  let (post, r) := dispatch callerAtDispatch started around
  complete env post callerAtComplete started r

theorem native_catch_exact (aborted : Bool) (e : Raised) :
    nativeCatch aborted e = (if aborted = true ∧ e.classified = false ∧
        (e.sameReason = true ∨ (e.errorInstance = true ∧ e.abortName = true))
      then asAbort e true else thrown e.fault) := by
  simp [nativeCatch, recognized, drNative, drRecognized]

theorem outer_catch_exact (caller started : Bool) (e : Raised) :
    outerCatch caller started e = (if caller = true ∧ e.classified = false ∧
        (e.sameReason = true ∨ (e.errorInstance = true ∧ e.abortName = true))
      then asAbort e started else thrown e.fault) := by
  rcases e with ⟨fault, classified, same, instance_, named⟩
  cases caller <;> cases classified <;> cases same <;> cases instance_ <;> cases named <;> rfl

theorem classified_failure_survives (e : Raised) (h : e.classified = true) (aborted started : Bool) :
    nativeCatch aborted e = thrown e.fault ∧ outerCatch aborted started e = thrown e.fault := by
  simp [native_catch_exact, outer_catch_exact, h]

theorem returned_failure_preserved (caller started : Bool) (r : Record) (failed : isFailure r = true) :
    dispatch caller started (.returned r) = (true, r) := by
  simp [dispatch, drReplace, failed]

theorem native_forwarded {α : Type} (caller : Option α) (w : DispatchSignals.Wrapper α)
    (events : List α) (e : Raised) (callerAtSettlement : Bool) :
    dispatch callerAtSettlement true (.returned (nativeAfter caller w events e)) =
      (true, nativeAfter caller w events e) := by
  apply returned_failure_preserved
  unfold nativeAfter nativeCatch
  split <;> rfl

/-- The bypass of post-execute matters: only the final content transform
can still change presentation or throw after a wrapper throws. -/
theorem wrapper_report_to_completion (env : ToolCompletion.Environment) (c later started : Bool) (e : Raised) :
    finishReport env c later started (.raised e) =
      recover (transform env.finalize (outerCatch c started e)) := by
  rfl

theorem neutral_failure_hides_entry (env : ToolCompletion.Environment) (e : Raised) (c later : Bool)
    (h : recognized e = false) :
    finishReport env c later true (.raised e) = finishReport env c later false (.raised e) := by
  simp [wrapper_report_to_completion, outerCatch, drKeepOuter, h]

/-- A caller cancellation recognized by the outer catch is attributable to
entry when finalization completes and its returned status can be observed. -/
theorem outer_cancel_status (env : ToolCompletion.Environment) (later started : Bool) (e : Raised)
    (h : recognized e = true) (r : Record)
    (done_ : transform env.finalize (asAbort e started) = .ok r) :
    (finishReport env true later started (.raised e)).status =
      .failure (errData {e.fault with info := some (abortInfo started)}) := by
  have identity := transform_preserves_identity _ _ _ done_
  simp [wrapper_report_to_completion, outerCatch, drKeepOuter, h, done_, recover]
  exact identity.1

open Classical in
/-- For a single delegation, specialize the outer cancellation report to the
actual approval, guard, lookup and signal conditions at the native boundary.
The caller may abort after this entry decision and before the outer catch. -/
theorem outer_cancel_from_admission {α : Type} (gate : String) (q : Approval.Question)
    (s : Approval.Stages) (caller : Option α) (w : DispatchSignals.Wrapper α)
    (env : ToolCompletion.Environment) (e : Raised) (h : recognized e = true) (r : Record)
    (done_ : transform env.finalize
      (asAbort e (Approval.admitsBody gate q (DispatchSignals.stages s caller w))) = .ok r) :
    let entered := Approval.admitsBody gate q (DispatchSignals.stages s caller w)
    (finishReport env true true entered (.raised e)).status =
      .failure (errData {e.fault with info := some (if
        (gate = "allow" ∨ (gate = "ask" ∧ Approval.accepted q)) ∧
        DispatchSignals.upstreamReady s ∧ caller = none ∧ w.live then abortInfo true else abortInfo false)}) := by
  classical
  dsimp only
  rw [outer_cancel_status env true _ e h r done_]
  have entry := DispatchSignals.native_entry_iff gate q s caller w
  cases he : Approval.admitsBody gate q (DispatchSignals.stages s caller w) with
  | false =>
    rw [ite_eq_right (fun hp => by have hh := entry.mpr hp; simp [he] at hh)]
  | true => rw [ite_eq_left (entry.mp he)]

end HarnessSecurity.DispatchReport
