import RestrictionOwner
import FreshRestrictionSource

namespace HarnessSecurity.RestoredRestriction

open Lean (Json)
open RestrictionHistory RestrictionOwner

/-- JSON after decoding, with current-version numbers represented in their
    canonical serialized form. Absence and JSON null remain distinct. -/
def field (v : Json) (name : String) := (v.getObjVal? name).toOption

def onlyKeys (v : Json) (keys : Array String) := match v.getObj? with
  | .error _ => false
  | .ok o => o.toList.all (fun p => keys.contains p.1)

def readString : Json → Option String
  | .str text => some text
  | _ => none

def strings : Json → Option (List String)
  | .arr a => a.toList.mapM readString
  | _ => none

def optionalArray (v : Json) (key : String) : Option (Option (List String)) :=
  (field v key).mapM strings

def filterValue (v : Json) : Option ToolScope.Filter := do
  guard (onlyKeys v Pure.ownFilterKeys)
  let allow ← optionalArray v "allow"
  let deny ← optionalArray v "deny"
  guard (allow.isSome || deny.isSome)
  return ⟨allow,deny⟩

/-- Project the parser onto entry to continuation. Malformed, unsupported and
    one-shot records all prevent restoreTarget from materializing a child. -/
def currentVersion : Option Json → Bool
  | some (.num n) => n.mantissa == Pure.ownDescriptorVersion * (10 : Int) ^ n.exponent
  | _ => false

def eligible (v : Json) :=
  currentVersion (field v "version") &&
  (field v "mode").bind readString == some "continuable" && onlyKeys v Pure.ownDescriptorKeys &&
  ["provider","label"].all (fun key => ((field v key).bind readString).isSome) &&
  ["agentProvider","agentModel","agentReasoningEffort","persona"].all
    (fun key => (field v key).all (fun x => (readString x).isSome))

def record (v : Json) : Option (Option ToolScope.Filter) :=
  if eligible v then (field v "toolFilter").mapM filterValue else none

private theorem read_all (xs : List Json) (names : List String) (ok : xs.mapM readString = some names) :
    xs = names.map Json.str := by
  induction xs generalizing names with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases got : readString x with
    | none => simp [got] at ok
    | some s =>
      cases tail : xs.mapM readString with
      | none => simp [got,tail] at ok
      | some t =>
        simp [got,tail] at ok
        subst names
        have hx : x = Json.str s := by cases x <;> simp_all [readString]
        simp [hx,ih t tail]

def arrayValue (names : List String) := Json.arr (names.map Json.str).toArray

private theorem optional_exact (v : Json) (key : String) (names : Option (List String))
    (ok : optionalArray v key = some names) : field v key = names.map arrayValue := by
  cases f : field v key with
  | none => simp [optionalArray,f] at ok; subst names; rfl
  | some x =>
    cases x <;> try (simp [optionalArray,f,strings] at ok)
    rename_i a
    cases t : a.toList.mapM readString with
    | none => simp [t] at ok
    | some vals =>
      simp [t] at ok
      subst names
      have eq := congrArg List.toArray (read_all _ _ t)
      simpa [arrayValue] using congrArg (fun z => some (Json.arr z)) eq

theorem exact_fields (v : Json) (mask : ToolScope.Filter) (ok : record v = some (some mask)) :
    ∃ raw, field v "toolFilter" = some raw ∧
      field raw "allow" = mask.allowNames.map arrayValue ∧ field raw "deny" = mask.denyNames.map arrayValue := by
  cases gate : eligible v <;> simp [record,gate] at ok
  cases rawField : field v "toolFilter" with
  | none => simp [rawField] at ok
  | some raw =>
    cases result : filterValue raw with
    | none => simp [rawField,result] at ok
    | some parsed =>
      simp [rawField,result] at ok
      subst mask
      cases keys : onlyKeys raw Pure.ownFilterKeys <;> simp [filterValue,keys] at result
      cases a : optionalArray raw "allow" <;> simp [a] at result
      cases d : optionalArray raw "deny" <;> simp [d] at result
      rename_i allow deny
      by_cases present : allow.isSome = true ∨ deny.isSome = true <;> simp [present] at result
      subst parsed
      exact ⟨raw,rfl,optional_exact _ _ _ a,optional_exact _ _ _ d⟩

structure Row where
  tag : String
  data : Json

def target (r : Row) := Pure.ownDescriptorEvent r.tag

def historical (rows : List Row) (inherited : Nat) : Option (Option ToolScope.Filter) := do
  let first ← (rows.drop inherited).find? target
  record first.data

theorem first_own (rows : List Row) (inherited : Nat) (f : Option ToolScope.Filter) :
    historical rows inherited = some f ↔ ∃ pre row tail,
      rows.drop inherited = pre ++ row :: tail ∧ (∀ x ∈ pre, x.tag ≠ "subagent/descriptor") ∧
      row.tag = "subagent/descriptor" ∧ record row.data = some f := by
  unfold historical
  cases eq : (rows.drop inherited).find? target with
  | none =>
    change (none : Option (Option ToolScope.Filter)) = some f ↔ _
    simp only [reduceCtorEq,false_iff]
    rintro ⟨pre,row,tail,split,prior,tag,_⟩
    have yes : (rows.drop inherited).find? target = some row := List.find?_eq_some_iff_append.mpr
      ⟨by simp [target,Pure.ownDescriptorEvent,tag],pre,tail,split,
        fun x hx => by simp [target,Pure.ownDescriptorEvent,prior x hx]⟩
    simp [eq] at yes
  | some real =>
    obtain ⟨hit,pre,tail,split,prior⟩ := List.find?_eq_some_iff_append.mp eq
    constructor
    · intro parsed
      exact ⟨pre,real,tail,split,fun x hx => by simpa [target,Pure.ownDescriptorEvent] using prior x hx,
        by simpa [target,Pure.ownDescriptorEvent] using hit,parsed⟩
    · rintro ⟨l,row,r,cut,no,tag,parsed⟩
      have yes : (rows.drop inherited).find? target = some row := List.find?_eq_some_iff_append.mpr
        ⟨by simp [target,Pure.ownDescriptorEvent,tag],l,r,cut,
          fun x hx => by simp [target,Pure.ownDescriptorEvent,no x hx]⟩
      obtain rfl := Option.some.inj (eq.symm.trans yes)
      exact parsed

theorem prefix_and_suffix (inherited earlier tail : List Row) (row : Row)
    (no : ∀ x ∈ earlier, x.tag ≠ "subagent/descriptor") (isRow : row.tag = "subagent/descriptor") :
    historical (inherited ++ (earlier ++ row :: tail)) inherited.length = record row.data := by
  have found : (earlier ++ row :: tail).find? target = some row :=
    List.find?_eq_some_iff_append.mpr ⟨by simp [target,Pure.ownDescriptorEvent,isRow],
      earlier,tail,rfl,fun x hx => by simp [target,Pure.ownDescriptorEvent,no x hx]⟩
  simp [historical,found]

theorem fresh_readback (provider label : String) (p m effort : Option String) :
    record (freshRecord provider label p m effort) = some none := by
  set_option maxRecDepth 16384 in
    cases p <;> cases m <;> cases effort <;> with_unfolding_all rfl

/-- A newer log row cannot introduce a historical restriction into a child
    whose first own descriptor is the stock local creator's snapshot. -/
theorem fresh_history (inherited pre tail : List Row) (no : ∀ x ∈ pre, x.tag ≠ "subagent/descriptor")
    (provider label : String) (p m effort : Option String) :
    historical (inherited ++ (pre ++ ⟨"subagent/descriptor",freshRecord provider label p m effort⟩ :: tail))
      inherited.length = some none := by
  rw [prefix_and_suffix _ _ _ _ no rfl,fresh_readback]

/-- Ready summarizes the other startup requirements (including ancestry,
    mount and prompt installation). The mask component is a proof observation. -/
def resume (s : State) (owner scope : Nat) (known : List String) (rows : List Row) (inherited : Nat)
    (ready uid unloading setup : Bool) : Option (State × Option ToolScope.Filter) := do
  let f ← historical rows inherited
  guard ready
  match f with
  | none => return (s,none)
  | some mask =>
    guard (Pure.effectAllows uid unloading && setup && check ⟨some scope,mask,known⟩ == "accepted")
    return (applyChild s owner scope known f uid unloading setup, some mask)

theorem restored_mask (s out : State) (owner scope : Nat) (known : List String)
    (rows : List Row) (inherited : Nat) (ready uid unloading setup : Bool) (mask : ToolScope.Filter)
    (ok : resume s owner scope known rows inherited ready uid unloading setup = some (out,some mask)) :
    historical rows inherited = some (some mask) ∧ check ⟨some scope,mask,known⟩ = "accepted" ∧
      out.retained = s.retained ++ [⟨owner,s.log.length⟩] ∧
      live out = live s ++ [⟨s.log.length,scope,mask⟩] := by
  cases hist : historical rows inherited with
  | none => simp [resume,hist] at ok
  | some f =>
    cases f with
    | none => cases ready <;> simp [resume,hist] at ok
    | some f =>
      cases ready <;> cases uid <;> cases unloading <;> cases setup <;> simp [resume,hist,Pure.effectAllows] at ok
      by_cases valid : check ⟨some scope,f,known⟩ = "accepted"
      · simp [valid] at ok
        obtain ⟨eq,rfl⟩ := ok
        subst out
        exact ⟨rfl,valid,child_install s owner scope known f valid⟩
      · simp [valid] at ok

/-- Recover the actual persisted arrays (including order and duplicates),
    along with the new wrapper retained by the restoring child fiber. -/
theorem restored_origin_json (s out : State) (owner scope : Nat) (known : List String)
    (rows : List Row) (inherited : Nat) (ready uid unloading setup : Bool) (mask : ToolScope.Filter)
    (ok : resume s owner scope known rows inherited ready uid unloading setup = some (out,some mask)) :
    out.retained = s.retained ++ [⟨owner,s.log.length⟩] ∧ ∃ pre row tail raw,
      rows.drop inherited = pre ++ row :: tail ∧ (∀ x ∈ pre, x.tag ≠ "subagent/descriptor") ∧
      row.tag = "subagent/descriptor" ∧ field row.data "toolFilter" = some raw ∧
      field raw "allow" = mask.allowNames.map arrayValue ∧ field raw "deny" = mask.denyNames.map arrayValue := by
  obtain ⟨history,_,held,_⟩ := restored_mask _ _ _ _ _ _ _ _ _ _ _ _ ok
  obtain ⟨pre,row,tail,split,first,tag,parsed⟩ := (first_own ..).mp history
  obtain ⟨raw,source,allow,deny⟩ := exact_fields _ _ parsed
  exact ⟨held,pre,row,tail,raw,split,first,tag,source,allow,deny⟩

theorem denied_inherited (s out : State) (owner scope : Nat) (known : List String)
    (rows : List Row) (inherited : Nat) (ready uid unloading setup : Bool) (mask : ToolScope.Filter)
    (ok : resume s owner scope known rows inherited ready uid unloading setup = some (out,some mask))
    (key : String) (denied : ToolScope.permits mask key = false) (g : Option (ToolScope.Registration α))
    (ancestors : List (Nat × Option (ToolScope.Registration α))) :
    view (live out) key g ancestors (scope,none) = none := by
  obtain ⟨_,_,_,masks⟩ := restored_mask _ _ _ _ _ _ _ _ _ _ _ _ ok
  cases seen : view (live out) key g ancestors (scope,none) with
  | none => rfl
  | some r =>
    rcases (view_iff ..).mp seen with own | ⟨_,_,permit⟩
    · cases own
    · have allow := permit ⟨s.log.length,scope,mask⟩ (by simp [masks]) (by simp)
      simp [denied] at allow

end HarnessSecurity.RestoredRestriction
