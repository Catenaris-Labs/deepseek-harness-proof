import CredentialList
import PiReadonlyPredicates
import «PiCheckOutputProgram.types»

namespace HarnessSecurity.PiReadonly

open CredentialRecordFile (Val Heap changeText finite)
open CredentialListIR (Rows Observation HiddenFields Host piReadOnly)

abbrev Edit (n : Nat) := Fin n → String → String → String

def transform (h : Heap n) (f : Edit n) : Heap n := fun i =>
  ⟨(h i).kind, (h i).fields.map fun (k,v) => (k, changeText (f i k) v)⟩

def field (h : Heap n) (i : Fin n) (key : String) := ((h i).fields.lookup key).getD .undef

private theorem lookup_edit (xs : List (String × Val n)) (f : String → String → String) (k : String) :
    ((xs.map fun (name,v) => (name, changeText (f name) v)).lookup k).getD .undef =
    changeText (f k) ((xs.lookup k).getD .undef) := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨name,v⟩ := row
    by_cases eq : k = name
    · subst name; simp
    · have no : (k == name) = false := beq_eq_false_iff_ne.mpr eq
      simpa only [List.map_cons, List.lookup, no] using ih

@[simp] theorem field_transform (h : Heap n) (f : Edit n) (i : Fin n) (k : String) :
    field (transform h f) i k = changeText (f i k) (field h i k) := lookup_edit ..

def stringValue : Val n → Bool | .text _ => true | _ => false
def absent : Val n → Bool | .undef => true | _ => false
def objectValue : Val n → Bool | .ref _ | .null => true | _ => false
def isNull : Val n → Bool | .null => true | _ => false
def isArray (h : Heap n) : Val n → Bool | .ref i => (h i).kind == .array | _ => false
def hasNumber : Val n → Bool | .number _ => true | _ => false
def isFinite : Val n → Bool | .number bits => finite bits | _ => false
def allStrings (h : Heap n) : Val n → Bool
  | .ref i => (h i).fields.all (fun entry => stringValue entry.2)
  | _ => false

def acceptedEnv (h : Heap n) (v : Val n) :=
  Predicates.environmentOK (absent v) (objectValue v) (!isNull v) (isArray h v) (allStrings h v)

/-- The received decoded object has ordinary own data fields in Object.entries order. -/
def classify (h : Heap n) (provider : String) (v : Val n) : Except String (String × String) := do
  let problem := Predicates.rowMessage provider
  if Predicates.rowInvalid (!objectValue v) (isNull v) (isArray h v) then throw problem
  let .ref i := v | throw problem
  let .text kind := field h i "type" | throw problem
  if kind = "api_key" then
    let key := field h i "key"
    if Pure.pcApiRow (Predicates.keyOK (absent key) (stringValue key)) (acceptedEnv h (field h i "env")) then
      return (provider, kind)
  else
    let exp := field h i "expires"
    if Pure.pcOauthRow kind (stringValue (field h i "access")) (stringValue (field h i "refresh"))
        (hasNumber exp) (isFinite exp) then return (provider, kind)
  throw problem

def validate (h : Heap n) (root : Val n) : Except String Rows := do
  if Predicates.rootInvalid (!objectValue root) (isNull root) (isArray h root) then throw Predicates.rootMessage
  let .ref i := root | throw Predicates.rootMessage
  (h i).fields.mapM fun (provider,v) => classify h provider v

/-- Only credential records' type fields must keep their values. Other strings,
    including an environment variable named "type", may change independently. -/
def sameTag (h : Heap n) (f : Edit n) : Val n → Prop
  | .ref i => changeText (f i "type") (field h i "type") = field h i "type"
  | _ => True

def publicTags (h : Heap n) (f : Edit n) : Val n → Prop
  | .ref i => ∀ row ∈ (h i).fields, sameTag h f row.2
  | _ => True

private theorem string_change (s : String → String) (v : Val n) :
    stringValue (changeText s v) = stringValue v := by cases v <;> rfl

private theorem env_change (h : Heap n) (f : Edit n) (s : String → String) (v : Val n) :
    acceptedEnv (transform h f) (changeText s v) = acceptedEnv h v := by
  cases v with
  | ref i =>
    change acceptedEnv (transform h f) (.ref i) = _
    simp only [acceptedEnv, allStrings, transform, isArray, List.all_map, Function.comp_def, string_change]
  | _ => rfl

private theorem classify_change (h : Heap n) (f : Edit n) (s : String → String) (p : String) (v : Val n)
    (keep : sameTag h f v) : classify (transform h f) p (changeText s v) = classify h p v := by
  cases v with
  | ref i =>
    change changeText (f i "type") (field h i "type") = field h i "type" at keep
    have absentEq (g : String → String) (v : Val n) : absent (changeText g v) = absent v := by cases v <;> rfl
    have numberEq (g : String → String) (v : Val n) : hasNumber (changeText g v) = hasNumber v := by cases v <;> rfl
    have finiteEq (g : String → String) (v : Val n) : isFinite (changeText g v) = isFinite v := by cases v <;> rfl
    change classify (transform h f) p (.ref i) = _
    have arr : isArray (transform h f) (.ref i) = isArray h (.ref i) := rfl
    simp only [classify, arr, field_transform, keep, absentEq, string_change,
      numberEq, finiteEq, env_change]
  | _ => rfl

private theorem entries_change (h : Heap n) (f : Edit n) (i : Fin n) (xs : List (String × Val n))
    (keep : ∀ x ∈ xs, sameTag h f x.2) :
    (xs.map (fun (k,v) => (k,changeText (f i k) v))).mapM (fun (k,v) => classify (transform h f) k v) =
    xs.mapM (fun (k,v) => classify h k v) := by
  induction xs with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨k,v⟩ := row
    simp only [List.map_cons, List.mapM_cons, ih (fun x hx => keep x (by simp [hx]))]
    rw [classify_change h f (f i k) k v (keep (k,v) (by simp))]

theorem validation_private (h : Heap n) (f : Edit n) (root : Val n) (keep : publicTags h f root) :
    validate (transform h f) root = validate h root := by
  cases root with
  | ref i =>
    simp only [validate, isArray, transform]
    rw [entries_change h f i _ keep]
    rfl
  | _ => rfl

inductive Disk (n : Nat) where
  | missing | error (message : String) | decoded (heap : Heap n) (root : Val n)

structure Loaded where
  cache : Option Rows
  diskRead : Bool
  result : Except String Rows

/-- Cache stores the public view of the credential object. Empty objects are
    truthy in JS. Read and JSON syntax errors supply the caught error message. -/
def load (cache : Option Rows) (disk : Disk n) : Loaded :=
  match cache with
  | some rows => ⟨some rows, false, .ok rows⟩
  | none =>
    let result : Except String Rows := match disk with
      | .missing => .ok []
      | .error msg => .error (Predicates.readMessage msg)
      | .decoded h root => validate h root
    match result with
    | .ok rows => ⟨some rows, true, .ok rows⟩
    | .error msg => ⟨none, true, .error ("Error: " ++ msg)⟩

structure Step where
  call : Observation
  cache : Option Rows
  diskRead : Bool
  deriving BEq, Repr

/-- A pre-load cancellation cannot populate the cache. A cancellation after
    validating the file leaves the newly installed cache available. -/
def list (cache : Option Rows) (disk : Disk n) (signal : Bool) (guards : List (Option String)) : Step :=
  let loaded := load cache disk
  let host : Host := ⟨fun _ => loaded.result, Except.ok, signal⟩
  let call := piReadOnly.observe host (fun _ _ => "") guards
  if call.trace.contains (.read .piLoad) then ⟨call, loaded.cache, loaded.diskRead⟩
  else ⟨call, cache, false⟩

theorem list_private (cache : Option Rows) (h : Heap n) (f : Edit n) (root : Val n)
    (keep : publicTags h f root) (signal : Bool) (guards : List (Option String)) :
    list cache (.decoded (transform h f) root) signal guards = list cache (.decoded h root) signal guards := by
  have eq : load cache (.decoded (transform h f) root) = load cache (.decoded h root) := by
    cases cache with
    | some => rfl
    | none => simp only [load, validation_private h f root keep]
  unfold list
  rw [eq]

theorem cached_file_irrelevant (rows : Rows) (a : Disk n) (b : Disk m) (signal : Bool) (guards : List (Option String)) :
    list (some rows) a signal guards = list (some rows) b signal guards := rfl

theorem early_abort (cache : Option Rows) (disk : Disk n) (message : String) :
    list cache disk true [some message] = ⟨⟨[.guardSignal], .rejected message⟩, cache, false⟩ := rfl

theorem late_abort (cache next : Option Rows) (disk : Disk n) (message : String) (rows : Rows)
    (didRead : Bool) (loaded : load cache disk = ⟨next,didRead,.ok rows⟩) :
    list cache disk true [none,some message] =
      ⟨⟨[.guardSignal,.read .piLoad,.guardSignal], .rejected message⟩,next,didRead⟩ := by
  unfold list
  rw [loaded]
  have eq := (CredentialList.pi_abort_order ⟨fun _ => .ok rows, Except.ok, true⟩
    (fun _ _ => "") rows message rfl rfl rfl).2.1
  simp only [eq]
  rfl

structure Attempt (n : Nat) where
  disk : Disk n
  signal : Bool
  guards : List (Option String)

def history (cache : Option Rows) : List (Attempt n) → List Step
  | [] => []
  | a :: rest =>
    let step := list cache a.disk a.signal a.guards
    step :: history step.cache rest

def Attempt.edited (a : Attempt n) (f : Edit n) : Attempt n :=
  {a with disk := match a.disk with | .decoded h v => .decoded (transform h f) v | other => other}

def Attempt.stable (a : Attempt n) (f : Edit n) : Prop :=
  match a.disk with | .decoded h v => publicTags h f v | _ => True

theorem history_private (attempts : List (Attempt n × Edit n)) (cache : Option Rows)
    (keep : ∀ x ∈ attempts, x.1.stable x.2) :
    history cache (attempts.map fun (a,f) => a.edited f) = history cache (attempts.map Prod.fst) := by
  induction attempts generalizing cache with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨disk, sig, guards⟩, f⟩ := x
    have tail := fun c => ih c (fun y hy => keep y (by simp [hy]))
    cases disk with
    | decoded h v =>
      have keys : publicTags h f v := keep _ (List.mem_cons_self ..)
      simp only [List.map_cons, Attempt.edited, history, list_private cache h f v keys]
      exact congrArg (List.cons _) (tail _)
    | _ =>
      simp only [List.map_cons, Attempt.edited, history]
      exact congrArg (List.cons _) (tail _)

end HarnessSecurity.PiReadonly
