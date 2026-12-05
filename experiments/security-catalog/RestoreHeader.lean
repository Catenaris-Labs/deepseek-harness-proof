import «RestoreHeaderProgram.types»

namespace HarnessSecurity.RestoreHeader

/-- Stable JS property reads. Integral Numbers use their represented value, so ±0 agree.
    Non-integral and non-finite Numbers all fail the safe-integer check. -/
inductive Field where
  | missing | null | text (s : String) | flag (b : Bool) | integer (i : Int) | otherNumber | other
  deriving DecidableEq, Repr, Inhabited

inductive Shape where
  | ordinary | nullProto | exotic | array | null | scalar
  deriving DecidableEq, Repr

structure Input where
  shape : Shape := .ordinary
  ownsSeedLength : Bool := false
  version : Field := .missing
  id : Field := .missing
  createdAt : Field := .missing
  cwd : Field := .missing
  parentSession : Field := .missing
  isSeeded : Field := .missing
  origin : Field := .missing
  delegationDepth : Field := .missing
  agentPreset : Field := .missing

def Field.present (v : Field) := v != .missing
def Field.isText : Field → Bool | .text _ => true | _ => false
def Field.isFlag : Field → Bool | .flag _ => true | _ => false
def Field.isNumber : Field → Bool | .integer _ | .otherNumber => true | _ => false
def Field.safe : Field → Bool
  | .integer i => decide (-9007199254740991 ≤ i ∧ i ≤ 9007199254740991)
  | _ => false
def Field.negative : Field → Bool | .integer i => decide (i < 0) | _ => false
def Field.absolute : Field → Bool | .text s => s.startsWith "/" | _ => false
def Input.seeded (h : Input) := h.isSeeded == .flag true

/-- First rejected guard in pinned source order, or zero. cwd uses Node's POSIX path semantics. -/
def issue (sid : String) (h : Input) : Int :=
  let isNull := h.shape == .null
  let obj := h.shape != .scalar
  let arr := h.shape == .array
  Pure.rhFirst
    (Pure.rhPrototype isNull obj arr (h.shape == .ordinary) (h.shape == .nullProto))
    (Pure.rhShape isNull obj arr)
    (Pure.rhSeedLength h.ownsSeedLength)
    (Pure.rhVersion (h.version == .integer Pure.rhCurrentVersion))
    (Pure.rhId (h.id == .text sid))
    (Pure.rhTime h.createdAt.isNumber h.createdAt.safe h.createdAt.negative)
    (Pure.rhCwdType h.cwd.present h.cwd.isText)
    (Pure.rhCwdAbsolute h.cwd.present h.cwd.absolute)
    (Pure.rhParent h.parentSession.present h.parentSession.isText)
    (Pure.rhSeeded h.isSeeded.isFlag)
    (Pure.rhOrigin h.origin.present (h.origin == .text "subagent"))
    (Pure.rhDepth h.delegationDepth.present h.delegationDepth.isNumber h.delegationDepth.safe h.delegationDepth.negative)
    (Pure.rhPreset h.agentPreset.present h.agentPreset.isText)

/-- Independent field specification for a stable data record on a POSIX host. -/
def validNat (v : Field) := ∃ i : Int, v = .integer i ∧ 0 ≤ i ∧ i ≤ 9007199254740991
def optionalText (v : Field) := v = .missing ∨ ∃ s, v = .text s
def Valid (sid : String) (h : Input) : Prop :=
  (h.shape = .ordinary ∨ h.shape = .nullProto) ∧ h.ownsSeedLength = false ∧
  h.version = .integer Pure.rhCurrentVersion ∧ h.id = .text sid ∧ validNat h.createdAt ∧
  (h.cwd = .missing ∨ ∃ s : String, h.cwd = .text s ∧ s.startsWith "/" = true) ∧
  optionalText h.parentSession ∧ (∃ b, h.isSeeded = .flag b) ∧
  (h.origin = .missing ∨ h.origin = .text "subagent") ∧
  (h.delegationDepth = .missing ∨ validNat h.delegationDepth) ∧ optionalText h.agentPreset

private theorem next_guard (b : Bool) (code next : Int) (nonzero : code ≠ 0) :
    (if b then code else next) = 0 ↔ b = false ∧ next = 0 := by
  cases b <;> simp [nonzero]

private theorem first_zero (a b c d e f g h i j k l m : Bool) :
    Pure.rhFirst a b c d e f g h i j k l m = 0 ↔
    a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false ∧ f = false ∧
    g = false ∧ h = false ∧ i = false ∧ j = false ∧ k = false ∧ l = false ∧ m = false := by
  simp [Pure.rhFirst, next_guard]

private theorem plain (s : Shape) :
    (Pure.rhPrototype (s == .null) (s != .scalar) (s == .array) (s == .ordinary) (s == .nullProto) = false ∧
     Pure.rhShape (s == .null) (s != .scalar) (s == .array) = false) ↔
    s = .ordinary ∨ s = .nullProto := by cases s <;> decide

private theorem time (v : Field) :
    Pure.rhTime v.isNumber v.safe v.negative = false ↔ validNat v := by
  cases v <;> simp [Pure.rhTime, Field.isNumber, Field.safe, Field.negative, validNat]
  omega

private theorem cwd_ok (v : Field) :
    (Pure.rhCwdType v.present v.isText = false ∧ Pure.rhCwdAbsolute v.present v.absolute = false) ↔
    v = .missing ∨ ∃ s : String, v = .text s ∧ s.startsWith "/" = true := by
  cases v <;> simp [Pure.rhCwdType, Pure.rhCwdAbsolute, Field.present, Field.isText, Field.absolute]

private theorem parent_ok (v : Field) : Pure.rhParent v.present v.isText = false ↔ optionalText v := by
  cases v <;> simp [Pure.rhParent,Field.present,Field.isText,optionalText]

private theorem depth_ok (v : Field) :
    Pure.rhDepth v.present v.isNumber v.safe v.negative = false ↔ v = .missing ∨ validNat v := by
  cases v <;> simp [Pure.rhDepth,Field.present,Field.isNumber,Field.safe,Field.negative,validNat]
  omega

private theorem seeded_ok (v : Field) : Pure.rhSeeded v.isFlag = false ↔ ∃ b, v = .flag b := by
  cases v <;> simp [Pure.rhSeeded,Field.isFlag]

theorem issue_zero_iff (sid : String) (h : Input) : issue sid h = 0 ↔ Valid sid h := by
  unfold issue Valid
  rw [first_zero, ← and_assoc, plain]
  simp only [← and_assoc (a := Pure.rhCwdType _ _ = false) (b := Pure.rhCwdAbsolute _ _ = false),
    cwd_ok, time, parent_ok, depth_ok, seeded_ok]
  simp [Pure.rhSeedLength,Pure.rhVersion,Pure.rhId,Pure.rhOrigin,Field.present,Pure.rhPreset,
    ← parent_ok, Pure.rhParent]
  grind

/-- Embed raw JS code units without coalescing surrogate halves. -/
def unitCode (u : Fin 65536) := if u.val < 0xd800 then u.val else u.val + 0x800

private theorem unit_valid (u : Fin 65536) : (unitCode u).isValidChar := by
  have := u.isLt
  unfold unitCode Nat.isValidChar
  split <;> omega

def unitChar (u : Fin 65536) := Char.ofNatAux (unitCode u) (unit_valid u)

private theorem unit_value (u : Fin 65536) : (unitChar u).toNat = unitCode u := by
  have := u.isLt
  simp [unitChar,Char.ofNatAux,Char.toNat,unitCode]

def encodeUnits (us : List (Fin 65536)) : String := String.ofList (us.map unitChar)

theorem encoded_identity (xs ys : List (Fin 65536)) : encodeUnits xs = encodeUnits ys ↔ xs = ys := by
  unfold encodeUnits
  rw [String.ofList_inj]
  apply List.map_inj_right
  intro a b eq
  have h := congrArg Char.toNat eq
  simp only [unit_value,unitCode] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem encoded_slash (u : Fin 65536) : unitChar u = '/' ↔ u.val = 47 := by
  constructor
  · intro eq
    have h := congrArg Char.toNat eq
    rw [unit_value] at h
    change unitCode u = 47 at h
    unfold unitCode at h
    split at h <;> omega
  · intro eq
    have : u = ⟨47,by decide⟩ := Fin.ext eq
    subst u
    decide

end HarnessSecurity.RestoreHeader
