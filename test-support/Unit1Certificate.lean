import Unit1

namespace GateCertificate
open Unit1

inductive ApprovalSetting | absent | allowed | rejected | cancelled | unavailable
  deriving DecidableEq

def ApprovalSetting.value : ApprovalSetting → Option Model.ApprovalOutcome
  | .absent => none
  | .allowed => some (.decided .allowed)
  | .rejected => some (.decided .rejected)
  | .cancelled => some (.decided .cancelled)
  | .unavailable => some .unavailable

def approvalSetting : Option Model.ApprovalOutcome → ApprovalSetting
  | none => .absent
  | some .unavailable => .unavailable
  | some (.decided .allowed) => .allowed
  | some (.decided .rejected) => .rejected
  | some (.decided .cancelled) => .cancelled

theorem approval_complete (a : Option Model.ApprovalOutcome) : (approvalSetting a).value = a := by
  cases a with
  | none => rfl
  | some x => cases x with
    | unavailable => rfl
    | decided d => cases d <;> rfl

inductive GuardWord | empty | one (a : Bool) | two (a b : Bool) | three (a b c : Bool)
  deriving DecidableEq

def GuardWord.bits : GuardWord → List Bool
  | .empty => [] | .one a => [a] | .two a b => [a,b] | .three a b c => [a,b,c]

theorem guards_complete (gs : List Bool) (bound : gs.length ≤ 3) : ∃ w : GuardWord, w.bits = gs := by
  cases gs with
  | nil => exact ⟨.empty,rfl⟩
  | cons a gs => cases gs with
    | nil => exact ⟨.one a,rfl⟩
    | cons b gs => cases gs with
      | nil => exact ⟨.two a b,rfl⟩
      | cons c gs => cases gs with
        | nil => exact ⟨.three a b c,rfl⟩
        | cons d gs => simp at bound

structure Sample where
  abort : Abort
  pre : Pre
  tool : GateTool
  approval : ApprovalSetting
  agent : Bool
  guards : GuardWord
  wrapper : Wrapper

def Sample.input (s : Sample) : GateInput :=
  ⟨s.tool,s.pre,s.approval.value,s.agent,s.guards.bits,s.abort,s.wrapper⟩

theorem samples_cover_domain (i : GateInput) (h : i.guards.length ≤ 3) : ∃ s : Sample, s.input = i := by
  obtain ⟨w,hw⟩ := guards_complete _ h
  exact ⟨⟨i.abort,i.pre,i.tool,approvalSetting i.approval,i.hasAgent,w,i.wrapper⟩,
    by simp [Sample.input,approval_complete,hw]⟩

/-- Literal observed columns in the existing TypeScript/JSON contract. -/
structure Observation where
  runs : Bool
  asked : Bool
  guardsCalled : Nat
  isError : Bool
  code : Option String
  name : Option String
  deniedBy : Option Nat
  deriving DecidableEq

def columns (o : GateOutput) : Observation :=
  ⟨o.runs,o.asked,o.guardsCalled,o.err.isSome,o.err.bind Err.code,o.err.bind Err.name,o.err.bind Err.deniedBy⟩

def Observation.wire (o : Observation) : Lean.Json := Lean.Json.mkObj [
  ("runs",Lean.toJson o.runs),("asked",Lean.toJson o.asked),("guardsCalled",Lean.toJson o.guardsCalled),
  ("isError",Lean.toJson o.isError),("code",Lean.toJson o.code),("name",Lean.toJson o.name),
  ("deniedBy",Lean.toJson o.deniedBy)]

theorem columns_are_wire (o : GateOutput) : (columns o).wire = Lean.toJson o := rfl

private def guardWords : List GuardWord := [.empty] ++
  [false,true].map .one ++
  ([false,true].flatMap (fun a => [false,true].map (.two a))) ++
  ([false,true].flatMap (fun a => [false,true].flatMap fun b => [false,true].map (.three a b)))

private theorem allWords (w : GuardWord) : w ∈ guardWords := by
  cases w with
  | empty => decide
  | one a => cases a <;> decide
  | two a b => cases a <;> cases b <;> decide
  | three a b c => cases a <;> cases b <;> cases c <;> decide

def checkBlock (measured : Sample → Observation) (a : Abort) (p : Pre) (t : GateTool) : Bool :=
  [ApprovalSetting.absent,.allowed,.rejected,.cancelled,.unavailable].all fun setting =>
  [false,true].all fun agent => guardWords.all fun w => [Wrapper.next,.short].all fun wrapper =>
    let s : Sample := ⟨a,p,t,setting,agent,w,wrapper⟩
    decide (measured s = columns (semantics .late s.input))

theorem agrees (measured : Sample → Observation)
    (blocks : ∀ a p t, checkBlock measured a p t = true) (s : Sample) : measured s = columns (semantics .late s.input) := by
  obtain ⟨a,p,t,setting,agent,w,wrapper⟩ := s
  have h := blocks a p t
  simp only [checkBlock,List.all_eq_true,decide_eq_true_eq] at h
  exact h setting (by cases setting <;> decide) agent (by cases agent <;> decide)
    w (allWords w) wrapper (by cases wrapper <;> decide)

theorem covers_original_input (measured : Sample → Observation)
    (blocks : ∀ a p t, checkBlock measured a p t = true) (i : GateInput) (bounded : i.guards.length ≤ 3) :
    ∃ s : Sample, s.input = i ∧ (measured s).wire = Lean.toJson (semantics .late i) := by
  obtain ⟨s,rfl⟩ := samples_cover_domain i bounded
  exact ⟨s,rfl,congrArg Observation.wire (agrees measured blocks s)⟩
end GateCertificate
