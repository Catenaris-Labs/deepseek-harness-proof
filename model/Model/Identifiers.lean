import Lean.Data.Json

namespace Model

/-- The Host uses the same JSON representation for identifiers from disjoint namespaces. -/
inductive IdDomain | session | toolCall | approval | job | promptRequest | message

structure Identifier (domain : IdDomain) where
  raw : String
  deriving DecidableEq, Repr

instance : Lean.FromJson (Identifier domain) := ⟨fun j => Identifier.mk <$> j.getStr?⟩
instance : Lean.ToJson (Identifier domain) := ⟨fun id => .str id.raw⟩
instance : Coe String (Identifier domain) := ⟨Identifier.mk⟩

abbrev SessionId := Identifier .session
abbrev ToolCallId := Identifier .toolCall
abbrev ApprovalId := Identifier .approval
abbrev JobId := Identifier .job
abbrev PromptRequestId := Identifier .promptRequest
abbrev MessageId := Identifier .message

/-- Journal positions and turn numbers are scoped to their enclosing session. -/
abbrev JournalSeq := Nat
abbrev TurnNumber := Nat
abbrev ToolName := String
abbrev ToolErrorCode := String

/-- Observed wire values. Judges also accept unknown strings as input for negative checks. -/
abbrev ApprovalOutcomeText := String
abbrev TurnEndKind := String
abbrev ToolResultFailed := Bool
abbrev ByteCount := Nat
abbrev ModelRequestCount := Nat
/-- Ordered marker values observed independently of the session journal. -/
abbrev EffectMarkers := List String

theorem identifier_json_roundtrip (i : Identifier domain) :
    Lean.fromJson? (Lean.toJson i) = Except.ok i := by cases i; rfl

end Model
