import PiNestedReceipt
import PiPendingTools
import «PiQueueProgram.types»

namespace HarnessSecurity.PiQueuedEntry
open PiInvocation PiPendingTools

def callable (x : Live) := nested x.catalog.cfg (names x.state) (values x.catalog.cfg x.catalog.all)

structure Queue where
  exclusive : Bool
  childHolds : Bool

/-- The first lookup supplies execution mode only. Dispatch has its own lookup. -/
def classify (x : Live) (c : Call) (held global : Bool) (sequential : Tool → Bool) : Queue :=
  let mode := (selection (callable x) c).any sequential
  let exclusive := Pure.queueExclusive held global mode
  ⟨exclusive,Pure.queueChildHolds held exclusive⟩

/-- State just before the host lookup. Actions during the start-event await
    always run. Actions attributed to the queue wait require an exclusive tail. -/
def atDispatch (x : Live) (c : Call) (held global : Bool) (mode : Tool → Bool)
    (duringStart duringWait : List Action) :=
  let announced := run x duringStart
  if (classify announced c held global mode).exclusive then run announced duringWait else announced

structure Frame where
  session : Live
  prepared : Option PiInvocation.Entry

def capture (x : Live) (c : Call) (assistant aborted : Bool) (code : Codec) : Frame :=
  ⟨x,do
    if Pure.queueMissingAssistant assistant || aborted then none else
      let t ← selection (callable x) c
      let raw ← code.prepare t c.raw
      let args ← code.validate t raw
      return ⟨t,c.id,args⟩⟩

/-- Session actions update the live registry and loadout. A prepared frame
    retains its wrapper, call ID and validated argument reference. -/
def advance (f : Frame) (actions : List Action) := actions.foldl
  (fun f a => {f with session := step f.session a}) f

def finish (f : Frame) (g : Gates) (ctx : Bool) :=
  if schedulerAllows g .direct && ctx then f.prepared else none

theorem advance_session (f : Frame) (actions : List Action) :
    (advance f actions).session = run f.session actions := by
  induction actions generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih {f with session := step f.session a}

theorem advance_binding (f : Frame) (actions : List Action) :
    (advance f actions).prepared = f.prepared := by
  induction actions generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih {f with session := step f.session a}

theorem queue_exclusive_iff (x : Live) (c : Call) (held global : Bool) (mode : Tool → Bool) :
    (classify x c held global mode).exclusive = true ↔ held = false ∧
      (global = true ∨ ∃ t, selection (callable x) c = some t ∧ mode t = true) := by
  cases h : selection (callable x) c <;> simp [classify,Pure.queueExclusive,h]

theorem inherited_queue (x : Live) (c : Call) (global : Bool) (mode : Tool → Bool)
    (start wait : List Action) :
    atDispatch x c true global mode start wait = run x start ∧
    (classify (run x start) c true global mode).childHolds = true := by
  simp [atDispatch,classify,Pure.queueExclusive,Pure.queueChildHolds]

private theorem capture_refines (x : Live) (c : Call) (g : Gates) (code : Codec)
    (present ctx : Bool) :
    finish (capture x c present g.aborted code) g ctx =
    if present then enter .direct (callable x) c g code ctx else none := by
  cases present with
  | false => simp [capture,finish,Pure.queueMissingAssistant]
  | true =>
    cases abort : g.aborted with
    | true =>
      have denied : enter .direct (callable x) c g code ctx = none := by
        cases h : enter .direct (callable x) c g code ctx with
        | none => rfl
        | some e =>
          have ok := ((enter_iff ..).mp h).2.2.2.1
          simp [abort] at ok
      simp [finish,capture,Pure.queueMissingAssistant,denied]
    | false =>
      cases sel : selection (callable x) c with
      | none => simp [finish,capture,Pure.queueMissingAssistant,enter,sel]
      | some t =>
        cases raw : code.prepare t c.raw with
        | none => simp [finish,capture,Pure.queueMissingAssistant,enter,sel,raw]
        | some pre =>
          cases valid : code.validate t pre <;>
            simp [finish,capture,Pure.queueMissingAssistant,enter,sel,raw,valid]

/-- An entry is possible exactly with the definition bound at dispatch,
    regardless of any subsequent modeled session actions. Hook resolution,
    cancellation and context creation are explicit outcomes of this call. -/
theorem history_entry_iff (initial : Live) (c : Call) (held global : Bool) (mode : Tool → Bool)
    (start wait later : List Action) (present : Bool) (g : Gates) (code : Codec)
    (ctx : Bool) (e : PiInvocation.Entry) :
    let x := atDispatch initial c held global mode start wait
    finish (advance (capture x c present g.aborted code) later) g ctx = some e ↔
      present = true ∧
      Pure.piCallable (x.catalog.cfg.exposure c.name) ((names x.state).contains c.name) = true ∧
      registry x.catalog.cfg x.catalog.all c.name = some e.tool ∧
      (∃ raw, code.prepare e.tool c.raw = some raw ∧ code.validate e.tool raw = some e.args) ∧
      e.id = c.id ∧ g.aborted = false ∧
      (g.hook = true → g.hookReturned = true ∧ g.hookAbort = false ∧ g.blocked = false) ∧ ctx = true := by
  dsimp only
  let x := atDispatch initial c held global mode start wait
  have keep : finish (advance (capture x c present g.aborted code) later) g ctx =
      finish (capture x c present g.aborted code) g ctx := by simp only [finish,advance_binding]
  rw [keep,capture_refines]
  cases present with
  | false => simp
  | true =>
    simp only [ite_true,true_and,enter_iff,canStart]
    unfold selection callable
    rw [nested_lookup,values_find]
    split <;> simp_all [x]

/-- Connect the issued audit identity to the authorized body. The start event
    carries the raw argument serialization, independently of validation. -/
theorem issued_entry_origin (s : PiNestedReceipt.Runner) (parent name wire : String) (raw : Nat)
    (initial : Live) (held global : Bool) (mode : Tool → Bool) (start wait later : List Action)
    (present : Bool) (g : Gates) (code : Codec) (ctx : Bool) (e : PiInvocation.Entry) :
    let (recorded,h) := PiNestedReceipt.beginCall s parent name wire
    let c : Call := ⟨name,raw,h.id⟩
    let x := atDispatch initial c held global mode start wait
    finish (advance (capture x c present g.aborted code) later) g ctx = some e →
      h.parent = parent ∧ e.id = parent ++ "/" ++ toString ((s.scopes parent).getD ⟨s.fresh,1⟩).nextId ∧
      recorded.events h.recorder = .start ⟨e.id,name,wire⟩ :: s.events h.recorder ∧
      registry x.catalog.cfg x.catalog.all name = some e.tool := by
  let h := (PiNestedReceipt.beginCall s parent name wire).2
  let c : Call := ⟨name,raw,h.id⟩
  intro body
  have auth := (history_entry_iff initial c held global mode start wait later present g code ctx e).mp body
  have same : e.id = h.id := auth.2.2.2.2.1
  obtain ⟨owner,identifier,issued⟩ := PiNestedReceipt.issued_start s parent name wire
  exact ⟨owner,same.trans identifier,same.symm ▸ issued,auth.2.2.1⟩

/-- A fresh call after the first resumes takes its definition from the final
    live registry. The prepared frame of the first call may refer to another. -/
theorem next_binding (f : Frame) (later : List Action) (c : Call) (g : Gates)
    (code : Codec) (present ctx : Bool) (e : PiInvocation.Entry)
    (body : finish (capture (advance f later).session c present g.aborted code) g ctx = some e) :
    let x := run f.session later
    registry x.catalog.cfg x.catalog.all c.name = some e.tool := by
  rw [advance_session,capture_refines] at body
  cases present <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,reduceCtorEq]
  exact (nested_enter_authority _ _ _ _ _ _ _ _ body).2

end HarnessSecurity.PiQueuedEntry
