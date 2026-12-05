import CredentialRefFile
import «CredentialRecordFileProgram.types»
import Mathlib.Data.Finset.Card

namespace HarnessSecurity.CredentialRecordFile
open CredentialRefresh Pure

/-- Finite decoded JS heap. Binary64 numbers retain the exponent bits needed
    by Number.isFinite. Objects share identity, including YAML alias cycles. -/
inductive Val (n : Nat) where
  | undef | null | boolean (b : Bool) | text (s : String) | number (bits : UInt64)
  | ref (id : Fin n) | unsupported
  deriving DecidableEq, Repr

inductive Kind | plain | array | foreign deriving DecidableEq, Repr
structure Node (n : Nat) where
  kind : Kind
  fields : List (String × Val n) -- enumerable own properties in JS order
abbrev Heap (n : Nat) := Fin n → Node n

inductive Fault | nonfinite | cycle | unsupported deriving DecidableEq, Repr

def finite (bits : UInt64) := ((bits >>> 52) &&& 2047) != 2047

def visit (heap : Heap n) (available : Finset (Fin n)) (v : Val n) : Option Fault :=
  match v with
  | .null | .boolean _ | .text _ => none
  | .number bits => if finite bits then none else some .nonfinite
  | .ref id =>
    if _h : id ∈ available then
      let node := heap id
      if recPlain (node.kind == .plain) (node.kind == .array) then
        node.fields.findSome? (fun field => visit heap (available.erase id) field.2)
      else some .unsupported
    else some .cycle
  | _ => some .unsupported
termination_by available.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset _h)

/-- An independent acceptance specification: every root-to-leaf path uses
    fresh container identities and ends in a JSON scalar or a valid container. -/
inductive Admitted (heap : Heap n) : Finset (Fin n) → Val n → Prop
  | nil (a) : Admitted heap a .null
  | boolean (a b) : Admitted heap a (.boolean b)
  | text (a s) : Admitted heap a (.text s)
  | number (a bits) (ok : finite bits = true) : Admitted heap a (.number bits)
  | container (a) (id : Fin n) (fresh : id ∈ a) (kind : (heap id).kind ≠ .foreign)
      (children : ∀ f ∈ (heap id).fields, Admitted heap (a.erase id) f.2) : Admitted heap a (.ref id)

private theorem findNone (xs : List α) (f : α → Option β) :
    xs.findSome? f = none ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : f a <;> simp [h,ih]

theorem valid_payload_iff (heap : Heap n) (a : Finset (Fin n)) (v : Val n) :
    visit heap a v = none ↔ Admitted heap a v := by
  generalize sz : a.card = m
  induction m using Nat.strong_induction_on generalizing a v with
  | h m ih =>
    cases v with
    | ref id =>
      rw [visit]
      by_cases fresh : id ∈ a
      · by_cases ordinary : (heap id).kind ≠ .foreign
        · have branch : recPlain ((heap id).kind == .plain) ((heap id).kind == .array) = true := by
            cases k : (heap id).kind <;> simp_all [recPlain]
          simp only [fresh, ↓reduceDIte, branch, ↓reduceIte, findNone]
          constructor
          · intro children
            exact .container _ _ fresh ordinary (fun f mem => (ih _ (sz ▸ Finset.card_lt_card (Finset.erase_ssubset fresh)) (a.erase id) f.2 rfl).mp (children f mem))
          · intro h
            cases h with
            | container _ _ _ _ children => exact fun f mem => (ih _ (sz ▸ Finset.card_lt_card (Finset.erase_ssubset fresh)) (a.erase id) f.2 rfl).mpr (children f mem)
        · have k : (heap id).kind = .foreign := by simpa using ordinary
          simp [fresh,k,recPlain]
          intro h
          cases h with | container _ _ _ good _ => exact good k
      · simp [fresh]; intro h; cases h with | container _ _ mem _ _ => contradiction
    | number bits =>
      cases h : finite bits with
      | false => simp [visit,h]; intro ok; cases ok with | number _ _ yes => simp [h] at yes
      | true => simp [visit,h]; exact .number _ _ h
    | null => simp [visit]; exact .nil _
    | boolean _ => simp [visit]; exact .boolean _ _
    | text _ => simp [visit]; exact .text _ _
    | undef | unsupported => simp [visit]; intro h; cases h

def diagnostic (place : String) : Fault → Diagnostic
  | .cycle => ⟨recCycleClass,recCycle place⟩
  | .nonfinite => ⟨recNonfiniteClass,recNonfinite place⟩
  | .unsupported => ⟨recUnsupportedClass,recUnsupported place⟩

def checkPayload (heap : Heap n) (place : String) (v : Val n) :=
  (visit heap Finset.univ v).map (diagnostic place)

/-- Replace string contents anywhere inside a grant, preserving sharing and property order. -/
def changeText (change : String → String) : Val n → Val n
  | .text s => .text (change s)
  | v => v

def changeHeap (change : String → String) (heap : Heap n) : Heap n :=
  fun i => ⟨(heap i).kind, (heap i).fields.map (fun (k,v) => (k,changeText change v))⟩

private theorem scan_eq (xs : List α) (left right : α → Option Fault)
    (h : ∀ x ∈ xs, left x = right x) : xs.findSome? left = xs.findSome? right := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x (by simp)]
    cases right x with
    | none => exact ih (fun y mem => h y (by simp [mem]))
    | some _ => rfl

theorem grant_text_private (change : String → String) (heap : Heap n) (a : Finset (Fin n)) (v : Val n) :
    visit (changeHeap change heap) a (changeText change v) = visit heap a v := by
  generalize sz : a.card = m
  induction m using Nat.strong_induction_on generalizing a v with
  | h m ih =>
    cases v with
    | ref id =>
      change visit (changeHeap change heap) a (.ref id) = visit heap a (.ref id)
      rw [visit, visit]
      by_cases fresh : id ∈ a
      · simp only [fresh, ↓reduceDIte, changeHeap]
        by_cases can : recPlain ((heap id).kind == .plain) ((heap id).kind == .array) = true
        · simp only [can, ↓reduceIte, List.findSome?_map]
          apply scan_eq
          exact fun f _ => ih _ (sz ▸ Finset.card_lt_card (Finset.erase_ssubset fresh)) _ f.2 rfl
        · simp [can]
      · simp [fresh]
    | _ => simp [changeText, visit]

theorem grant_diagnostic_private (change : String → String) (heap : Heap n) (place : String) (v : Val n) :
    checkPayload (changeHeap change heap) place (changeText change v) = checkPayload heap place v := by
  simp [checkPayload,grant_text_private]

theorem read_write_payload_agree (heap : Heap n) (key file : String) (v : Val n) :
    (checkPayload heap (recReadLocation key file) v).isNone =
      (checkPayload heap (recWriteLocation key) v).isNone := by simp [checkPayload]

/-- Ordinary unmodified prototypes and own-key lookup for the known schema
    fields. Object.entries is supplied by the decoded heap. -/
def mapping (heap : Heap n) : Val n → Option (List (String × Val n))
  | .ref i => if (heap i).kind == .array then none else some (heap i).fields
  | _ => none

def segment (s : String) := match s.toList with
  | [] => false
  | c::cs => c.isLower && cs.all (fun x => x.isLower || x.isDigit || x == '-')

def address (s : String) : Except Diagnostic Unit := do
  let [scope,id] := s.splitOn "/" | throw ⟨recAddressClass,recAddress s⟩
  for x in [scope,id] do
    unless segment x do throw ⟨recSegmentClass,recSegment x⟩

def checkFields (file key : String) (fields : List (String × Val n)) (allowed : Array String) :
    Except Diagnostic Unit := do
  if let some field := fields.find? (fun f => !allowed.contains f.1) then
    throw ⟨recUnknownFieldClass,recUnknownField key file field.1⟩

def envEntry (file key : String) (row : String × Val n) : Except Diagnostic (String × String) := do
  let (name,value) := row
  unless CredentialRpc.validRef name do throw ⟨rfNameClass,rfNameMessage name⟩
  let .text s := value | throw ⟨recBadEnvValueClass,recBadEnvValue key name file⟩
  if s.isEmpty then throw ⟨recBadEnvValueClass,recBadEnvValue key name file⟩
  pure (name,s)

def environment (heap : Heap n) (file key : String) (v : Val n) : Except Diagnostic (Option (List (String × String))) := do
  if v = .undef then return none
  let some fields := mapping heap v | throw ⟨recBadEnvClass,recBadEnv key file⟩
  let values ← fields.mapM (envEntry file key)
  -- Assignment of a string to the inherited __proto__ setter of {} creates no own field.
  return some (values.filter (fun f => f.1 != "__proto__"))

inductive Stored (n : Nat) where
  | apiKey (key : Option String) (env : Option (List (String × String)))
  | grant (payload : Val n)
  deriving DecidableEq, Repr

def parseOne (heap : Heap n) (quote : Val n → String) (file key : String) (v : Val n) :
    Except Diagnostic (Stored n) := do
  let some fields := mapping heap v | throw ⟨recNotMapClass,recNotMap key file⟩
  let field := fun k => (fields.lookup k).getD .undef
  let kind := field "kind"
  if kind = .text recApiTag then
    checkFields file key fields recApiFields
    let secret ← match field "key" with
      | .undef => pure none
      | .text s => if s.isEmpty then throw ⟨recBadKeyClass,recBadKey key file⟩ else pure (some s)
      | _ => throw ⟨recBadKeyClass,recBadKey key file⟩
    return .apiKey secret (← environment heap file key (field "env"))
  if kind = .text recGrantTag then
    checkFields file key fields recGrantFields
    let some payload := fields.lookup "payload" | throw ⟨recNoPayloadClass,recNoPayload key file⟩
    if let some e := checkPayload heap (recReadLocation key file) payload then throw e
    return .grant payload
  if kind = .undef then throw ⟨recNoKindClass,recNoKind key file⟩
  throw ⟨recUnknownKindClass,recUnknownKind key file (quote kind)⟩

/-- With the grant tag and exactly its payload field, file admission is
    equivalent to the path-based specification, for every decoded heap. -/
theorem grant_record_iff (heap : Heap n) (quote : Val n → String) (file key : String) (entry payload : Val n)
    (schema : mapping heap entry = some [("kind",.text recGrantTag),("payload",payload)]) :
    parseOne heap quote file key entry = .ok (.grant payload) ↔ Admitted heap Finset.univ payload := by
  rw [← valid_payload_iff]
  cases outcome : visit heap Finset.univ payload <;>
    simp [parseOne,schema,checkFields,recGrantFields,List.lookup_cons,
      checkPayload,outcome,recGrantTag,recApiTag,Bind.bind,Except.bind,Pure.pure,Except.pure]


abbrev Store (n : Nat) := List (String × Stored n)

def parse (heap : Heap n) (quote : Val n → String) (file : String) (records : Val n) :
    Except Diagnostic (Store n) := do
  if records = .undef ∨ records = .null then return []
  let some rows := mapping heap records | throw ⟨recSectionClass,recSection file⟩
  rows.mapM (fun (k,v) => do address k; pure (k, ← parseOne heap quote file k v))

def tag : Stored n → String | .apiKey .. => recApiTag | .grant _ => recGrantTag
def listed (store : Store n) := store.map (fun (k,v) => (k,tag v))
def described (store : Store n) (key : String) := (store.lookup key).map tag

theorem metadata_private (store : Store n) (change : String → Stored n → Stored n)
    (keep : ∀ k v, tag (change k v) = tag v) (key : String) :
    let next := store.map (fun (k,v) => (k,change k v))
    listed next = listed store ∧ described next key = described store key := by
  induction store with
  | nil => simp [listed,described]
  | cons row tail ih =>
    rcases row with ⟨k,v⟩
    dsimp only at ih ⊢
    obtain ⟨ls,ds⟩ := ih
    constructor
    · simp_all [listed]
    · by_cases same : key = k
      · subst k; simp [described,keep]
      · have ne : (key == k) = false := beq_eq_false_iff_ne.mpr same
        simpa only [described,List.map_cons,List.lookup_cons,ne] using ds

/-- Projection for a fresh version-1 read whose preceding refs check succeeded. -/
def attempt (heap : Heap n) (quote : Val n → String) (file text : String) (records : Val n) : Attempt (Store n) :=
  ⟨false,.ok (),.ok text,false,match parse heap quote file records with
    | .error e => .error (.other e) | .ok rows => .ok ⟨rows,[]⟩⟩

theorem rejected_refresh (heap : Heap n) (quote : Val n → String) (file text : String) (records : Val n)
    (old : Cache (Store n)) (delta : Store n → Store n → List (StockEvents.Space × String))
    (fresh : some text ≠ old.text) (bad : parse heap quote file records = .error err) :
    refresh file [] delta old (attempt heap quote file text records) =
      ⟨old,[],[.failed CredentialRefreshData.failureHeading file,.error err]⟩ := by
  apply rejected_atomic
  apply parse_failure (err := .other err) file [] old (attempt heap quote file text records) text rfl rfl rfl fresh rfl
  simp [attempt,bad]

/-- A locked settings write reconciles first. Only an admitted or unchanged
    snapshot reaches the remaining editor, represented by its possible error. -/
def writeMessage (file : String) (old : Cache (Store n)) (a : Attempt (Store n))
    (edit : Cache (Store n) → Option String) : Option String :=
  match select file [] old a with
  | .rejected e => some e.message
  | .idle => edit old
  | .install next _ => edit next

theorem rejected_settings_write (heap : Heap n) (quote : Val n → String) (file text ref value id : String)
    (records : Val n) (old : Cache (Store n)) (edit : Cache (Store n) → Option String)
    (fresh : some text ≠ old.text) (bad : parse heap quote file records = .error err)
    (valid : CredentialRpc.validRef ref = true) (nonempty : value.isEmpty = false) :
    let failure := writeMessage file old (attempt heap quote file text records) edit
    let reason := CredentialRpc.reason ref (.set value) true failure
    (CredentialRpc.wire id reason).text = (CredentialRpc.wire id
      (some ⟨CredentialRpcData.rejected,err.message,AccountWire.object [("ref",AccountWire.str ref)]⟩)).text ∧
      CredentialRpc.modelsMessage reason = some err.message := by
  have rejected := parse_failure (err := .other err) file [] old (attempt heap quote file text records)
    text rfl rfl rfl fresh rfl (by simp [attempt,bad])
  simp only [writeMessage,rejected,CredentialRefresh.diagnostic,CredentialRpc.refused_set ref value err.message valid nonempty,
    CredentialRpc.modelsMessage]
  exact ⟨True.intro,rfl⟩

end HarnessSecurity.CredentialRecordFile
