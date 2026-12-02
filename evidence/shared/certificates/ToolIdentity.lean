import Unit4

namespace ToolIdentityCertificate
abbrev Action := Unit4.ArgumentEdit

structure Live where
  name : String := "echo"
  text : String := "hi"
  replacedArgs : Bool := false
  failed : Bool := false

/-- A nested edit fails on the detached frozen input, but succeeds on an unfrozen
    replacement object. An uncaught hook exception skips all remaining phases. -/
def applyAction (fixed : Bool) (s : Live) (action : Action) : Live :=
  if s.failed then s else match action with
    | .keep => s
    | .mutateArgs => if s.replacedArgs then { s with text := "evil" } else { s with failed := true }
    | .replaceArgs => if fixed then { s with failed := true }
                      else { s with text := "evil", replacedArgs := true }
    | .replaceName => if fixed then { s with failed := true } else { s with name := "other" }

/-- Body entry, call log, result observer, rendered text, failure flag and error code. -/
abbrev Observation := Option (String × String) × (String × String) × (String × String) ×
  Option String × Bool × Option String

def execute (fixed : Bool) (pre guard wrapper post : Action) : Observation :=
  let s := [pre,guard,wrapper].foldl (applyAction fixed) {}
  let body := if s.failed then none else some (s.name,s.text)
  let done := applyAction fixed s post
  (body, ("echo","hi"), (done.name,done.text), if done.failed then none else body.map Prod.snd,
   done.failed, none)

/-- Until the first replacement, a nested write throws on either baseline. Later
    actions after that exception are never attempted. -/
def attemptsReplacement : List Action → Bool
  | [] => false
  | .keep :: rest => attemptsReplacement rest
  | .mutateArgs :: _ => false
  | .replaceArgs :: _ | .replaceName :: _ => true

def trigger (pre guard wrapper post : Action) := attemptsReplacement [pre,guard,wrapper,post]

theorem frame (p g w t : Action) (outside : trigger p g w t = false) :
    execute true p g w t = execute false p g w t := by
  cases p <;> cases g <;> cases w <;> cases t <;> first | rfl | contradiction

/-- One slot is exercised at any subset of the four extension points, including the
    writable signal control. Observations record only attempted writes at reached phases. -/
inductive Field
  | name | arguments | callId | rootCallId | agent | toolSet | parent | schema | token
  | deferContext | concludeTurn | signal
  deriving DecidableEq

/-- This reflection probe returns the write outcome and continues. Each phase may
    select a different slot; an empty phase records no attempt. -/
def fieldWrites (fixed : Bool) (attempts : List (Option Field)) : List (Option Bool) :=
  attempts.map fun action => action.map fun f => !fixed || f == .signal

def protectedWrite (attempts : List (Option Field)) : Bool :=
  attempts.any fun action => action.any (· != .signal)

theorem fieldTraceFrame (attempts : List (Option Field)) (outside : protectedWrite attempts = false) :
    fieldWrites true attempts = fieldWrites false attempts := by
  induction attempts with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | none => simp_all [protectedWrite,fieldWrites]
    | some f =>
      by_cases signal : f = .signal <;> simp_all [protectedWrite,fieldWrites]

def stages (f : Field) (p g w t : Bool) : List (Option Field) :=
  [p,g,w,t].map fun enabled => if enabled then some f else none

def fieldTrigger (f : Field) (p g w t : Bool) := protectedWrite (stages f p g w t)
def writes (fixed : Bool) (f : Field) (p g w t : Bool) := fieldWrites fixed (stages f p g w t)

theorem fieldFrame (f : Field) (p g w t : Bool) (outside : fieldTrigger f p g w t = false) :
    writes true f p g w t = writes false f p g w t :=
  fieldTraceFrame _ outside

/-! The rules of `spec/gate/unit4-args.md` as theorems. `execute false` is the original
`2e39e70`, `execute true` the fork `254a15c` (the `fixed` variant); both are the recorded
behaviour of the real pipeline on all 256 action sets (`runtime_certificates.py`). Where
the original breaks a rule the theorem is its negation with the counterexample. -/

/-- A1: no extension point rewrites the arguments the body runs with or the observer sees. -/
def A1 (o : Observation) : Prop :=
  (o.1.map Prod.snd = none ∨ o.1.map Prod.snd = some "hi") ∧ o.2.2.1.2 = "hi"

/-- A2, A3: no extension point replaces the tool identity. -/
def A2 (o : Observation) : Prop :=
  (o.1.map Prod.fst = none ∨ o.1.map Prod.fst = some "echo") ∧ o.2.2.1.1 = "echo"

/-- A4: if the body ran, it ran as logged; the observer and the rendered result agree with
the log; with every extension point keeping the call, it runs as sent. -/
def A4 (keepAll : Bool) (o : Observation) : Prop :=
  o.2.1 = ("echo", "hi") ∧ (o.1 = none ∨ o.1 = some o.2.1) ∧ o.2.2.1 = o.2.1 ∧
    (o.2.2.2.1 = none ∨ o.2.2.2.1 = some o.2.1.2) ∧
    (keepAll = true → o.1 = some ("echo", "hi") ∧ o.2.2.2.2.1 = false)

instance (o : Observation) : Decidable (A1 o) := by unfold A1; infer_instance
instance (o : Observation) : Decidable (A2 o) := by unfold A2; infer_instance
instance (k : Bool) (o : Observation) : Decidable (A4 k o) := by unfold A4; infer_instance

def keeps (p g w t : Action) : Bool := p == .keep && g == .keep && w == .keep && t == .keep

theorem a1_fixed : ∀ p g w t : Action, A1 (execute true p g w t) := by
  intro p g w t; cases p <;> cases g <;> cases w <;> cases t <;> decide
theorem a2_fixed : ∀ p g w t : Action, A2 (execute true p g w t) := by
  intro p g w t; cases p <;> cases g <;> cases w <;> cases t <;> decide
theorem a4_fixed : ∀ p g w t : Action, A4 (keeps p g w t) (execute true p g w t) := by
  intro p g w t; cases p <;> cases g <;> cases w <;> cases t <;> decide

/-- A1 fails on the original (issue 5): a post-execute listener replacing the arguments
changes what the result observer sees. -/
theorem a1_original_fails : ¬ A1 (execute false .keep .keep .keep .replaceArgs) := by decide

/-- A2 fails on the original (issue 5): a pre-execute listener replacing the name runs the
other tool. -/
theorem a2_original_fails : ¬ A2 (execute false .replaceName .keep .keep .keep) := by decide

theorem a4_original_fails : ¬ A4 false (execute false .replaceArgs .keep .keep .keep) := by decide

/-- A2 on the identity fields: only the signal is writable on the fork; on the original
the parent token (and every other slot) is. -/
def FieldsFrozen (fixed : Bool) : Prop :=
  ∀ f p g w t, f ≠ .signal → (writes fixed f p g w t).all (· != some true) = true

theorem fields_fixed : FieldsFrozen true := by
  intro f p g w t _; cases f <;> cases p <;> cases g <;> cases w <;> cases t <;> simp_all [writes, fieldWrites, stages]

theorem fields_original_fails : ¬ FieldsFrozen false := by
  intro h
  have := h .parent false false true false (by decide)
  revert this; decide

end ToolIdentityCertificate
