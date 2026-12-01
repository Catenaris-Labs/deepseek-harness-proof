import «IdentityProgram.types»
import Unit4

namespace DshIdentity
open Model Unit4

/-- An attempted ordinary field assignment observed after it returns or its
    strict-mode write exception is caught. The separate patch sets descriptors. -/
def applyEdit (h : CallHead) : HeadAssignment → CallHead
  | .name n => {h with name := Pure.nameWrite h.name n}
  | .arguments a => {h with args := Pure.argumentWrite h.args a}

private theorem edits_keep (h : CallHead) (edits : List HeadAssignment) : edits.foldl applyEdit h = h := by
  induction edits with
  | nil => rfl
  | cons e rest ih => cases e <;> exact ih

def visit (logged : CallHead) (before after : List HeadAssignment) (canEnter : CallHead → Bool) : DispatchVisit :=
  let current := before.foldl applyEdit logged
  ⟨logged, acceptedValue (canEnter current) current, after.foldl applyEdit current⟩

theorem dispatch_bound (s : SessionState) (k : CardOccurrence) (r : RunSlot)
    (seen : s.runs k = some r) (fresh : s.visits k = none)
    (live : r.phase = .running) (openCall : r.result = none)
    (before after : List HeadAssignment) (canEnter : CallHead → Bool) :
    (visit r.declared before after canEnter).bound = true := by
  have agree : ((executionMachine true true).step s (.dispatch k before after canEnter)).visits k =
      some (visit r.declared before after canEnter) := by
    rw [dispatch_observation s k r seen fresh live openCall]
    simp [visit, edits_keep]
  have registered := frozen_dispatch_agrees_with_journal (checked := true) s k r seen fresh live openCall before after canEnter
  rw [agree] at registered
  exact Option.some.inj registered

private def edit (head : String × String) : ArgumentEdit → String × String
  | .keep => head
  | .replaceName => (Pure.nameWrite head.1 "replacement", head.2)
  | .replaceArgs => (head.1, Pure.argumentWrite head.2 "replacement")
  | .mutateArgs => (head.1, Pure.frozenText head.2)

private theorem edit_keeps (h : String × String) (e : ArgumentEdit) : edit h e = h := by cases e <;> rfl

/-- Unit4's echo fixture. Body entry, result rendering and error are supplied
    observations of the harness; a clean no-hook invocation succeeds. -/
def output (i : ArgumentInput) (ran rendered failed : Bool) : ArgumentOutput :=
  let sent := (sentTool,sentText)
  let body := edit (edit (edit sent i.pre) i.guard) i.wrapper
  let observer := edit body i.post
  {executedTool := if ran then some body.1 else none, executedText := if ran then some body.2 else none,
   loggedTool := some sent.1, loggedText := some sent.2, observedTool := some observer.1,
   observedText := some observer.2, renderedText := if rendered then some observer.2 else none,
   isError := failed, code := none}

private theorem meets (i : ArgumentInput) (ran rendered failed : Bool)
    (clean : allKeep i = true → ran = true ∧ failed = false) : Spec i (output i ran rendered failed) := by
  cases ran <;> cases rendered <;> cases failed <;> cases keep : allKeep i <;>
    simp_all [Spec, clauses, output, edit_keeps]

theorem as_logged (i : ArgumentInput) (ran rendered failed : Bool)
    (clean : allKeep i = true → ran = true ∧ failed = false) (t : String)
    (hr : (output i ran rendered failed).executedTool = some t) :
    let o := output i ran rendered failed
    o.executedTool = o.loggedTool ∧ o.executedText = o.loggedText :=
  ran_as_logged _ _ (meets _ _ _ _ clean) t hr

theorem as_sent (i : ArgumentInput) (ran rendered failed : Bool)
    (clean : allKeep i = true → ran = true ∧ failed = false) (t : String)
    (hr : (output i ran rendered failed).executedTool = some t) :
    t = sentTool ∧ (output i ran rendered failed).executedText = some sentText :=
  ran_as_sent _ _ (meets _ _ _ _ clean) t hr

theorem observed (i : ArgumentInput) (ran rendered failed : Bool)
    (clean : allKeep i = true → ran = true ∧ failed = false) :
    let o := output i ran rendered failed
    o.observedTool = o.loggedTool ∧ o.observedText = o.loggedText :=
  observed_as_logged _ _ (meets _ _ _ _ clean)

end DshIdentity
