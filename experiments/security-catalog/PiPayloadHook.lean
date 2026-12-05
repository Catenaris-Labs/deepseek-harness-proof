import PiRequestTools
import PiHookRegistrations
import «PiPayloadHookProgram.types»

namespace HarnessSecurity.PiPayloadHook

/-- A root identifies a defined JS value (including null). The heap is separate:
    returning undefined or throwing can still leave changes to reachable objects. -/
structure Effects (Handler Root Heap Error : Type) where
  invoke : Handler → Root → Heap → Heap × Except Error (Option Root)
  report : Handler → Error → Heap → Option Heap

variable {Handler Root Heap Error : Type}

def pick (test : Bool → Bool) (before : Root) (after : Option Root) : Root :=
  if test after.isNone then after.getD before else before

def step (effects : Effects Handler Root Heap Error) (h : Handler) (s : Heap × Root) :
    Option (Heap × Root) :=
  let (next, result) := effects.invoke h s.2 s.1
  match result with
  | .ok out => some (next, pick Pure.hookDefined s.2 out)
  | .error err => (effects.report h err next).map (fun reported => (reported, s.2))

/-- Each entry identifies both the registering extension and its handler.
    setup supplies the registry snapshot taken after context creation. -/
def dispatch (registry : Option (List (List Handler))) (s : Heap × Root)
    (setup : Heap → Option (Heap × List (List Handler))) (effects : Effects Handler Root Heap Error) :
    Option (Heap × Root) := do
  if !(registry.getD []).any (fun handlers => !handlers.isEmpty) then return s
  let (ready, batches) ← setup s.1
  batches.flatten.foldlM (fun a h => step effects h a) (ready, s.2)

/-- Select the Responses API argument following completion of its onPayload hook. -/
def sdkArg (original : Root) (out : Option Root) := pick Pure.providerDefined original out

theorem sdk_defined (a b : Root) : sdkArg a (some b) = b := rfl
theorem sdk_undefined (a : Root) : sdkArg a none = a := rfl

theorem no_handler (registry : Option (List (List Handler))) (s : Heap × Root) (setup)
    (effects : Effects Handler Root Heap Error)
    (empty : (registry.getD []).any (fun group => !group.isEmpty) = false) :
    dispatch registry s setup effects = some s := by simp [dispatch, empty]

/-- The fixed CLI's built-in factory entry files contain no direct registration
    for this event. User extensions and registrations through helpers require
    independent coverage before using this as a runtime registry fact. -/
theorem stock_direct_events : directRegistrations.all (fun entry =>
    !(entry.2.contains "before_provider_request")) = true := by decide

theorem handled_throw (effects : Effects Handler Root Heap Error) (h : Handler) (s : Heap × Root)
    (after reported : Heap) (err : Error) (threw : effects.invoke h s.2 s.1 = (after, .error err))
    (ok : effects.report h err after = some reported) :
    step effects h s = some (reported, s.2) := by simp [step, threw, ok]

theorem reporter_abort (effects : Effects Handler Root Heap Error) (h : Handler) (s : Heap × Root)
    (after : Heap) (err : Error) (threw : effects.invoke h s.2 s.1 = (after, .error err))
    (failed : effects.report h err after = none) :
    step effects h s = none := by simp [step, threw, failed]

private theorem fold_preserves (effects : Effects Handler Root Heap Error)
    (P : Heap × Root → Prop) (handlers : List Handler)
    (stable : ∀ h ∈ handlers, ∀ a b, P a → step effects h a = some b → P b)
    (a b : Heap × Root) (initial : P a) (done_ : handlers.foldlM (fun a h => step effects h a) a = some b) : P b := by
  induction handlers generalizing a with
  | nil => cases done_; exact initial
  | cons h tail ih =>
    cases first : step effects h a with
    | none => simp [List.foldlM_cons, first] at done_
    | some next =>
      simp [List.foldlM_cons, first] at done_
      exact ih (fun k hk => stable k (List.mem_cons_of_mem _ hk)) next
        (stable h (by simp) a next initial first) done_

/-- A restriction on any observed request field survives arbitrary registered
    callbacks if each successful step (including mutations and error reporting)
    preserves it. Only handlers in this request's snapshot need the premise. -/
theorem snapshot_preserves (effects : Effects Handler Root Heap Error)
    (registry : Option (List (List Handler))) (s : Heap × Root) (setup)
    (active : (registry.getD []).any (fun group => !group.isEmpty) = true)
    (ready : Heap) (groups : List (List Handler)) (context : setup s.1 = some (ready,groups))
    (P : Heap × Root → Prop) (initial : P (ready,s.2))
    (stable : ∀ h ∈ groups.flatten, ∀ a b, P a → step effects h a = some b → P b)
    (out : Heap × Root) (ok : dispatch registry s setup effects = some out) : P out := by
  simp [dispatch,active,context] at ok
  exact fold_preserves effects P groups.flatten stable _ _ initial ok

open PiBody PiRequestTools PiJSONWire Pure in
theorem tool_field_at_sdk (registry : Option (List (List Handler)))
    (effects : Effects Handler Root Heap Error) (setup) (s : Heap × Root)
    (empty : (registry.getD []).any (fun group => !group.isEmpty) = false)
    (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (k : Slot)
    (readFields : Heap → Root → Fields)
    (body : readFields s.1 s.2 = fields ops signed r opts) :
    (dispatch registry s setup effects).map (fun out =>
      (members (readFields out.1 (sdkArg s.2 (some out.2)))).lookup k.key) =
      some ((predicted ops signed r opts k).bind stringify) := by
  rw [no_handler _ _ _ _ empty]
  simpa [sdk_defined, body] using congrArg some (encoded_slot ops signed r opts k)

end HarnessSecurity.PiPayloadHook
