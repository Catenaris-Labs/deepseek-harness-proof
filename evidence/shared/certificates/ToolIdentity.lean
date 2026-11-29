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

end ToolIdentityCertificate
