import ApprovalProjection
import Waterfall
import «DispatchGuardsProgram.types»

namespace HarnessSecurity.RestoredDispatch
open Pure PolicyCache PolicyPersistence PolicyHistory ApprovalProjection

/-- Synchronous outcomes of callbacks on the actual invocation. An exception
    leaves the scan and is caught at prepare. Structured info is preserved. -/
inductive Guard
  | pass | reason (message : String) | denial (message : String) (info : Option Lean.Json) | raised

def normalized : Guard → Guard
  | .reason msg => .denial msg none
  | other => other

def first : List Guard → Guard
  | [] => .pass
  | .pass :: rest => first rest
  | g :: _ => normalized g

theorem all_pass_iff (guards : List Guard) :
    first guards = .pass ↔ ∀ g ∈ guards, g = .pass := by
  induction guards with
  | nil => simp [first]
  | cons g rest ih => cases g <;> simp [first,normalized,ih]

theorem first_refusal (before : List Guard) (g : Guard) (after : List Guard)
    (clear : ∀ x ∈ before, x = .pass) (stops : g ≠ .pass) :
    first (before ++ g :: after) = normalized g := by
  induction before with
  | nil => cases g <;> simp_all [first]
  | cons x xs ih =>
    have eq := clear x (by simp)
    subst x
    exact ih (fun y hy => clear y (by simp [hy]))

/-- chain is the nearest-first parent walk. For a stable registry these are
    all installed guards; with mutating callbacks the inputs describe the
    values yielded by each live iterator, in order. -/
def ordered (global : List Guard) (chain : List Nat) (layer : Nat → List Guard) :=
  global ++ chain.reverse.flatMap layer

theorem scope_clear_iff (global : List Guard) (chain : List Nat) (layer : Nat → List Guard) :
    first (ordered global chain layer) = .pass ↔
      (∀ g ∈ global, g = .pass) ∧ (∀ k ∈ chain, ∀ g ∈ layer k, g = .pass) := by
  simp only [all_pass_iff,ordered,List.mem_append,List.mem_flatMap,List.mem_reverse]
  constructor
  · intro h
    exact ⟨fun g hg => h g (Or.inl hg), fun k hk g hg => h g (Or.inr ⟨k,hk,hg⟩)⟩
  · rintro ⟨left,right⟩ g (hg | ⟨k,hk,hg⟩)
    · exact left g hg
    · exact right k hk g hg

def childGuard (name : String) (captured pending : Bool) :=
  if dgAbstains captured pending then Guard.pass else .reason (dgReason name)

structure Attempt where
  prior : List E
  between : List E
  entry : Value
  config : Option String
  question : Approval.Question
  ask : ApprovalLog.Ask
  askOK : Bool
  decisionOK : Bool

/-- The audit log data does not influence whether the source request returns
    a grant; it is still necessary for both append operations to succeed. -/
def Attempt.reply (a : Attempt) :=
  requestAt a.prior a.between a.entry a.config a.question a.ask [] [] .null .null a.askOK a.decisionOK

/-- The extensible pre-execute result is sampled before serviceAsk, while
    guard callbacks and cancellations are sampled afterwards. -/
def dispatches (gate : String) (a : Attempt) (st : Approval.Stages) (guards : List Guard) : Bool :=
  let allowed := a.question.service && a.question.agent && (a.reply == some "allowed-once")
  let decision := dshEffective gate (if allowed then "allow" else "deny")
  let refused := match first guards with | .pass => false | _ => true
  st.ready && !st.cancelledOnEntry && !st.prepareThrew &&
    dshDispatch (dshPrepare decision refused st.cancelledAsk st.cancelledLate)

theorem dispatch_iff (gate : String) (a : Attempt) (st : Approval.Stages) (gs : List Guard) :
    dispatches gate a st gs = true ↔
    st.ready = true ∧ st.cancelledOnEntry = false ∧ st.prepareThrew = false ∧
    (gate = "allow" ∨ (gate = "ask" ∧ a.question.service = true ∧ a.question.agent = true ∧
      a.reply = some "allowed-once")) ∧ (∀ g ∈ gs, g = .pass) ∧
    st.cancelledAsk = false ∧ st.cancelledLate = false := by
  rw [← all_pass_iff]
  by_cases permit : a.question.service = true ∧ a.question.agent = true ∧ a.reply = some "allowed-once" <;>
    by_cases ask : gate = "ask" <;> by_cases allow : gate = "allow" <;>
    cases h : first gs <;>
    simp_all [dispatches,dshDispatch,dshPrepare,dshEffective,Bool.and_eq_true,and_assoc]
    <;> split <;> simp_all

/-- The prepared control arm is supplied by the pipeline. Waterfall models
    the selected execute listeners and their attempts to call next. -/
def bodies (gate : String) (a : Attempt) (st : Approval.Stages) (gs : List Guard)
    (d : Waterfall.Dispatch) :=
  Waterfall.nativeCount {d with prepared := if dispatches gate a st gs then "dispatch" else "final-result"}

theorem at_most_once (gate : String) (a : Attempt) (st : Approval.Stages) (gs : List Guard)
    (d : Waterfall.Dispatch) : bodies gate a st gs d ≤ 1 := Waterfall.native_count_le_one _

theorem guarded_approval_entry (sid : String) (h : Header) (ops : List Op)
    (row : Option (Record Value)) (n : Int) (a : Attempt) (st : Approval.Stages)
    (global : List Guard) (chain : List Nat) (layer : Nat → List Guard) (d : Waterfall.Dispatch) :
    let s := ApprovalProjection.run sid h ops
    a.prior = s.events → row ∈ [s.slot.memory,s.slot.file] →
    prepared applyEvent initial 1 row sid h (numbered 0 s.events) = .ok n a.entry →
    (bodies "ask" a st (ordered global chain layer) d = 1 ↔
      st.ready = true ∧ st.cancelledOnEntry = false ∧ st.prepareThrew = false ∧
      a.question.service = true ∧ a.question.agent = true ∧
      (s.events.foldl applyEvent initial).turnOpen = true ∧ a.askOK = true ∧ a.decisionOK = true ∧
      a.question.earlyAbort = false ∧ effective ((s.events ++ askedEvent :: a.between).foldl applyEvent initial) a.config ≠ "never" ∧
      a.question.abortWon = false ∧ a.question.answerThrew = false ∧ a.question.raw = "allowed-once" ∧
      (∀ g ∈ global, g = .pass) ∧ (∀ k ∈ chain, ∀ g ∈ layer k, g = .pass) ∧
      st.cancelledAsk = false ∧ st.cancelledLate = false ∧
      d.abortedAtBody = false ∧ d.definitionFound = true ∧
      Waterfall.innerCount (Waterfall.run (Waterfall.selected d.hasFilter d.hooks) d.attempts).2 = 1) := by
  dsimp only
  intro prior member restored
  have reply := request_grant_iff sid h ops row n a.entry a.between a.config a.question a.ask
    [] [] .null .null a.askOK a.decisionOK member restored
  have aligned : a.reply = requestAt (ApprovalProjection.run sid h ops).events a.between a.entry a.config
      a.question a.ask [] [] .null .null a.askOK a.decisionOK := by rw [Attempt.reply,prior]
  have clear := scope_clear_iff global chain layer
  rw [all_pass_iff] at clear
  unfold bodies
  rw [Waterfall.native_entry_iff]
  have arm (b : Bool) : (if b then "dispatch" else "final-result") = "dispatch" ↔ b = true := by
    cases b <;> decide
  simp only [arm,dispatch_iff,clear,aligned,reply,and_assoc]
  simp [and_assoc]

theorem child_final_state_blocks (gate : String) (a : Attempt) (st : Approval.Stages)
    (gs : List Guard) (d : Waterfall.Dispatch) (name : String) (captured pending : Bool)
    (installed : childGuard name captured pending ∈ gs) (terminal : captured = true ∨ pending = true) :
    bodies gate a st gs d = 0 := by
  have refuses : childGuard name captured pending ≠ .pass := by
    rcases terminal with h | h <;> simp [childGuard,dgAbstains,h]
  have blocked : dispatches gate a st gs = false := by
    cases result : dispatches gate a st gs with
    | false => rfl
    | true => exact False.elim (refuses (((dispatch_iff ..).mp result).2.2.2.2.1 _ installed))
  simp [bodies,blocked,Waterfall.nativeCount,wfDispatchArm]

end HarnessSecurity.RestoredDispatch
