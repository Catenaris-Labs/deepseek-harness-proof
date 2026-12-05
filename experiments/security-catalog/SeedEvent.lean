import ToolRecord
import «SeedEventProgram.types»

namespace HarnessSecurity.SeedEvent
open Lean Fork

/-- Only these three scalar reads distinguish the sign of zero at this boundary. -/
structure Signs where
  seq : List Nat := []
  turn : List Nat := []
  step : List Nat := []

def safe (n : Int) : Bool := decide (-9007199254740991 ≤ n ∧ n ≤ 9007199254740991)

def integer (v : Json) := v.getInt?.toOption

def entries (v : Json) : List (String × Json) := (v.getObj?.toOption.map (·.toList)).getD []

def enabled (j : Json) := j.getBool?.toOption == some true

def common (e : Json) (pos : Nat) (negativeZero : Bool) : Bool :=
  let seq := integer (val e "seq")
  let time := integer (val e "time")
  e.getObj?.isOk && (entries e).all (Pure.seKey ·.1) &&
    !Pure.seBadEnvelope (val e "type").getStr?.isOk (val e "seq").getNum?.isOk (seq.any safe)
      (decide (seq.getD 0 < 0)) negativeZero (val e "time").getNum?.isOk (time.any safe)
      (ToolRecord.own e "data") (ToolRecord.own e "ignorable") (enabled (val e "ignorable")) &&
    !Pure.seWrongIndex (seq.getD 0) pos

def settlement (d : Json) (turnZero stepZero : Bool) : Bool :=
  let turn := val d "turn"
  let step := val d "step"
  !Pure.seBadSettlement turn.getNum?.isOk ((integer turn).any safe) (decide ((integer turn).getD 0 < 0)) turnZero
    step.getNum?.isOk ((integer step).any safe) (decide ((integer step).getD 0 < 0)) stepZero
    (val d "stream").getArr?.isOk

def defaultsOK (h config : Json) : Bool :=
  if !ToolRecord.own h "adapterDefaults" then true else
    let ds := val h "adapterDefaults"
    let kv := entries ds
    ds.getObj?.isOk && !kv.isEmpty &&
      !Pure.seBadDefaults (kv.any fun p => !Pure.seAdapterKey p.1) (kv.any fun p => !enabled p.2)
        (enabled (val ds "reasoningEffort")) (ToolRecord.own config "reasoningEffort")
        (enabled (val ds "maxTokens")) (ToolRecord.own config "maxTokens")

/-- This checks only the conditions imposed by restore. In particular it does not
    add an independent schema for maxTokens or require a non-array tools value to be absent. -/
def request (d : Json) : Bool :=
  let h := val d "header"
  let config := val h "config"
  let effort := val config "reasoningEffort"
  d.getObj?.isOk && h.getObj?.isOk && !ToolRecord.own h "system" &&
    !((val h "tools").getArr?.toOption.any (·.isEmpty)) &&
    ToolRecord.nonempty config "provider" && ToolRecord.nonempty config "model" &&
    !Pure.seBadEffort (ToolRecord.own config "reasoningEffort") effort.getStr?.isOk ((txt config "reasoningEffort") == "") &&
    defaultsOK h config && !Pure.seBadReason (txt d "reason") &&
    !Pure.seBadSeries (ToolRecord.own d "startsSeries") (enabled (val d "startsSeries"))

def checked (e : Json) (pos : Nat) (signs : Signs) :=
  common e pos (signs.seq.contains pos) &&
    (kind e != "request/header" || request (data e)) &&
    (!(kind e == "assistant/attempt" || kind e == "assistant/message") ||
      settlement (data e) (signs.turn.contains pos) (signs.step.contains pos))

def accepted (history : List Json) (signs : Signs) :=
  (List.range history.length).all fun i => history[i]?.any (fun e => checked e i signs)

theorem checked_at (history : List Json) (signs : Signs) (i : Nat) (e : Json)
    (ok : accepted history signs = true) (atPos : history[i]? = some e) : checked e i signs = true := by
  have lt := (List.getElem?_eq_some_iff.mp atPos).choose
  have := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  simpa [atPos] using this

def Ordered (e : Json) (pos : Nat) (negativeZero : Bool) : Prop :=
  integer (val e "seq") = some (pos : Int) ∧ pos ≤ 9007199254740991 ∧ negativeZero = false ∧
  ∃ t : Int, integer (val e "time") = some t ∧ -9007199254740991 ≤ t ∧ t ≤ 9007199254740991

theorem common_ordered (e : Json) (pos : Nat) (nz : Bool) (ok : common e pos nz = true) :
    Ordered e pos nz := by
  unfold common at ok
  unfold Ordered
  cases hs : integer (val e "seq") <;> cases ht : integer (val e "time") <;>
    simp_all [Pure.seBadEnvelope,Pure.seWrongIndex,safe]
  omega

/-- Shape of an admitted materialized V4 row, independently of the event-specific payload. -/
theorem common_iff (e : Json) (pos : Nat) (nz : Bool) : common e pos nz = true ↔
    e.getObj?.isOk = true ∧
    (∀ p ∈ entries e, p.1 ∈ ["type","seq","time","data","surfaceOp","sourceEventSeqs","ignorable"]) ∧
    (val e "type").getStr?.isOk = true ∧ (val e "seq").getNum?.isOk = true ∧
    (val e "time").getNum?.isOk = true ∧ ToolRecord.own e "data" = true ∧
    (ToolRecord.own e "ignorable" = true → enabled (val e "ignorable") = true) ∧ Ordered e pos nz := by
  unfold common Ordered
  cases hs : integer (val e "seq") <;> cases ht : integer (val e "time") <;>
    simp_all [Pure.seBadEnvelope,Pure.seWrongIndex,Pure.seKey,safe]
  grind

theorem settlement_iff (d : Json) (tz sz : Bool) : settlement d tz sz = true ↔
    (val d "turn").getNum?.isOk = true ∧ (val d "step").getNum?.isOk = true ∧
    (∃ t : Int, integer (val d "turn") = some t ∧ 0 ≤ t ∧ t ≤ 9007199254740991) ∧
    (∃ n : Int, integer (val d "step") = some n ∧ 0 ≤ n ∧ n ≤ 9007199254740991) ∧
    tz = false ∧ sz = false ∧ (val d "stream").getArr?.isOk = true := by
  unfold settlement
  cases ht : integer (val d "turn") <;> cases hs : integer (val d "step") <;>
    simp_all [Pure.seBadSettlement,safe]
  grind

theorem defaults_iff (h config : Json) : defaultsOK h config = true ↔
    let ds := val h "adapterDefaults"
    ToolRecord.own h "adapterDefaults" = false ∨
      (ds.getObj?.isOk = true ∧ (entries ds).isEmpty = false ∧
       (∀ p ∈ entries ds, (p.1 = "reasoningEffort" ∨ p.1 = "maxTokens") ∧ enabled p.2 = true) ∧
       (enabled (val ds "reasoningEffort") = true → ToolRecord.own config "reasoningEffort" = true) ∧
       (enabled (val ds "maxTokens") = true → ToolRecord.own config "maxTokens" = true)) := by
  cases present : ToolRecord.own h "adapterDefaults" <;>
    simp [defaultsOK,present,Pure.seBadDefaults,Pure.seAdapterKey]
  grind

theorem permitted_default (h config : Json) (k : String) (v : Json) (ok : defaultsOK h config = true)
    (present : ToolRecord.own h "adapterDefaults" = true) (member : (k,v) ∈ entries (val h "adapterDefaults")) :
    (k = "reasoningEffort" ∨ k = "maxTokens") ∧ enabled v = true := by
  simp [defaultsOK,present,Pure.seBadDefaults] at ok
  have key : Pure.seAdapterKey k = true := by grind
  have value : enabled v = true := by grind
  simpa [Pure.seAdapterKey] using And.intro key value

theorem default_has_setting (h config : Json) (ok : defaultsOK h config = true)
    (present : ToolRecord.own h "adapterDefaults" = true) :
    let ds := val h "adapterDefaults"
    (enabled (val ds "reasoningEffort") = true → ToolRecord.own config "reasoningEffort" = true) ∧
    (enabled (val ds "maxTokens") = true → ToolRecord.own config "maxTokens" = true) := by
  simp [defaultsOK,present,Pure.seBadDefaults] at ok
  dsimp only
  grind

theorem request_iff (d : Json) : request d = true ↔
    let h := val d "header"
    let config := val h "config"
    d.getObj?.isOk = true ∧ h.getObj?.isOk = true ∧ ToolRecord.own h "system" = false ∧
    ((val h "tools").getArr?.toOption.any (·.isEmpty)) = false ∧
    txt config "provider" ≠ "" ∧ txt config "model" ≠ "" ∧
    (ToolRecord.own config "reasoningEffort" = true →
      (val config "reasoningEffort").getStr?.isOk = true ∧ txt config "reasoningEffort" ≠ "") ∧
    defaultsOK h config = true ∧
    (txt d "reason" = "initial" ∨ txt d "reason" = "resume" ∨ txt d "reason" = "change" ∨ txt d "reason" = "series") ∧
    (ToolRecord.own d "startsSeries" = true → enabled (val d "startsSeries") = true) := by
  simp [request, ToolRecord.nonempty, Pure.seBadEffort, Pure.seBadReason, Pure.seBadSeries]
  grind

theorem request_contract (d : Json) (ok : request d = true) :
    let h := val d "header"
    let config := val h "config"
    txt config "provider" ≠ "" ∧ txt config "model" ≠ "" ∧ ToolRecord.own h "system" = false ∧
    (txt d "reason" = "initial" ∨ txt d "reason" = "resume" ∨ txt d "reason" = "change" ∨ txt d "reason" = "series") ∧
    (ToolRecord.own d "startsSeries" = true → enabled (val d "startsSeries") = true) ∧ defaultsOK h config = true := by
  simp [request,ToolRecord.nonempty,Pure.seBadReason,Pure.seBadSeries] at ok
  dsimp only
  grind

end HarnessSecurity.SeedEvent
