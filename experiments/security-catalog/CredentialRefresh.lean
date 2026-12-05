import RecordEquality
import CredentialRefreshData
import «CredentialRefreshProgram.types»

namespace HarnessSecurity.CredentialRefresh
open CredentialRefreshData StockEvents

structure Issue where
  code : String
  positions : List (Nat × Nat)
  parserMessage : String
  deriving Repr

def Issue.publicPart (i : Issue) := (i.code,i.positions.head?)

def renderPart (v : String × Option (Nat × Nat)) := describe v.1 <|
  (v.2.map fun p => position p.1 p.2).getD ""

def describeIssue := renderPart ∘ Issue.publicPart

structure Diagnostic where
  name : String
  message : String
  deriving DecidableEq, Repr

inductive Failure
  | syntax (first : Issue) (rest : List Issue)
  | other (observed : Diagnostic)

def diagnostic (filename : String) : Failure → Diagnostic
  | .syntax first rest => ⟨"Error",syntaxMessage filename ((first::rest).map describeIssue)⟩
  | .other err => err

/-- Only the JS logger call arguments and a thrown error's name and message
    are observed. Stack, cause and the logger backend have separate semantics. -/
inductive Warning
  | failed (format filename : String)
  | error (diagnostic : Diagnostic)
  | ignored (format keys filename : String)
  deriving DecidableEq, Repr

structure Cache (α : Type) where
  text : Option String
  data : α
  deriving Repr, DecidableEq

structure Parsed (α : Type) where
  data : α
  quotedIgnored : List String -- JSON.stringify observations on the ignored keys

structure ReadError where
  code : Option String
  observed : Diagnostic

/-- Stat and canonicalization are OS observations. The mode is checked before
    readFile. The intervening filesystem state may change. -/
def checkMode (filename : String) (windows : Bool) (stat : Except ReadError Nat)
    (canonical : Except Diagnostic Unit) : Except Diagnostic Unit :=
  match stat with
  | .error err => if err.code == some "ENOENT" then canonical else .error err.observed
  | .ok mode =>
    if windows || (mode &&& groupOtherMask) == 0 then .ok ()
    else .error ⟨"Error", modeMessage filename (String.ofList (Nat.toDigits 8 (mode &&& 511)))⟩

structure Attempt (α : Type) where
  closedAtEntry : Bool
  checked : Except Diagnostic Unit -- assertOwnerOnly
  read : Except ReadError String
  closedAfterRead : Bool
  parsed : Except Failure (Parsed α) -- parseCredentialsDocument on changed, present text

inductive Decision (α : Type)
  | idle
  | rejected (error : Diagnostic)
  | install (next : Cache α) (ignored : List String)

inductive Probe | check | read | parse deriving DecidableEq, Repr

/-- Ordered calls into the OS preflight, file reader and parser, together
    with the resulting publication decision. ENOENT goes through the reader
    and reaches the empty-store branch without invoking the YAML parser. -/
def evaluate (filename : String) (empty : α) (old : Cache α) (attempt : Attempt α) :
    List Probe × Decision α := Id.run do
  if attempt.closedAtEntry then return ([],.idle)
  if let .error err := attempt.checked then return ([.check],.rejected err)
  let text ← match attempt.read with
    | .ok s => pure (some s)
    | .error err =>
      if Pure.crRethrow (err.code == some "ENOENT") then return ([.check,.read],.rejected err.observed)
      pure none
  if Pure.crSkip (text == old.text) attempt.closedAfterRead then return ([.check,.read],.idle)
  match text with
  | none => return ([.check,.read],.install ⟨none,empty⟩ [])
  | some _ =>
    match attempt.parsed with
    | .error err => return ([.check,.read,.parse],.rejected (diagnostic filename err))
    | .ok doc => return ([.check,.read,.parse],.install ⟨text,doc.data⟩ doc.quotedIgnored)

def select (filename : String) (empty : α) (old : Cache α) (attempt : Attempt α) :=
  (evaluate filename empty old attempt).2

structure Output (α : Type) where
  cache : Cache α
  notices : List (Space × String)
  warnings : List Warning

def publish (filename : String) (delta : α → α → List (Space × String)) (old : Cache α) :
    Decision α → Output α
  | .idle => ⟨old,[],[]⟩
  | .rejected err => ⟨old,[],[.failed failureHeading filename,.error err]⟩
  | .install next ignored =>
    ⟨next,delta old.data next.data,
      if ignored.isEmpty then [] else [.ignored ignoredHeading (String.intercalate ", " ignored) filename]⟩

def refresh (filename : String) (empty : α) (delta : α → α → List (Space × String))
    (old : Cache α) (a : Attempt α) := publish filename delta old (select filename empty old a)

theorem closed_idle (file : String) (empty : α) (old : Cache α) (a : Attempt α)
    (closed : a.closedAtEntry = true) : select file empty old a = .idle := by simp [select,evaluate,closed]

theorem mode_gate_iff (file : String) (windows : Bool) (mode : Nat) (canonical : Except Diagnostic Unit) :
    checkMode file windows (.ok mode) canonical = .ok () ↔ windows = true ∨ mode &&& groupOtherMask = 0 := by
  cases windows <;> by_cases b : mode &&& groupOtherMask = 0 <;> simp [checkMode,b]

theorem failed_check_no_read (file : String) (empty : α) (old : Cache α) (a : Attempt α)
    (live : a.closedAtEntry = false) (denied : a.checked = .error err) :
    (evaluate file empty old a).1 = [.check] := by simp [evaluate,live,denied]

/-- The YAML parser is reached exactly on an admitted, changed, present read
    that is still live. In particular neither a read error nor ENOENT is parsed. -/
theorem parse_gate_iff (file : String) (empty : α) (old : Cache α) (a : Attempt α) :
    Probe.parse ∈ (evaluate file empty old a).1 ↔
      a.closedAtEntry = false ∧ a.checked = .ok () ∧ a.closedAfterRead = false ∧
        ∃ s, a.read = .ok s ∧ some s ≠ old.text := by
  rcases a with ⟨entry,mode,read,closed,parsed⟩
  cases entry <;> cases mode <;> simp [evaluate]
  rename_i passed
  cases passed
  cases read with
  | ok s =>
    by_cases equal : some s = old.text <;> cases closed <;> cases parsed <;>
      simp [Pure.crSkip,equal]
  | error err =>
    by_cases missing : err.code = some "ENOENT" <;> cases closed <;>
      simp [Pure.crRethrow,Pure.crSkip,missing]
    split <;> simp

theorem mode_failure (file : String) (empty : α) (old : Cache α) (a : Attempt α)
    (live : a.closedAtEntry = false) (denied : a.checked = .error err) :
    select file empty old a = .rejected err := by simp [select,evaluate,live,denied]

theorem read_failure (file : String) (empty : α) (old : Cache α) (a : Attempt α)
    (live : a.closedAtEntry = false) (checked : a.checked = .ok ()) (failed : a.read = .error err)
    (other : err.code ≠ some "ENOENT") : select file empty old a = .rejected err.observed := by
  simp [select,evaluate,live,checked,failed,Pure.crRethrow,other]

theorem missing_installs_empty (file : String) (empty : α) (old : Cache α) (a : Attempt α)
    (live : a.closedAtEntry = false) (checked : a.checked = .ok ()) (failed : a.read = .error err)
    (missing : err.code = some "ENOENT") (present : old.text = some previous) (still : a.closedAfterRead = false) :
    select file empty old a = .install ⟨none,empty⟩ [] := by
  simp [select,evaluate,live,checked,failed,Pure.crRethrow,missing,present,Pure.crSkip,still]

theorem cached_idle (file : String) (empty : α) (old : Cache α) (a : Attempt α) (s : String)
    (live : a.closedAtEntry = false) (checked : a.checked = .ok ()) (read : a.read = .ok s)
    (cached : old.text = some s) : select file empty old a = .idle := by
  simp [select,evaluate,live,checked,read,Pure.crSkip,cached]

theorem parsed_installs (file : String) (empty : α) (old : Cache α) (a : Attempt α) (s : String)
    (live : a.closedAtEntry = false) (checked : a.checked = .ok ()) (read : a.read = .ok s)
    (different : some s ≠ old.text) (still : a.closedAfterRead = false) (parsed : a.parsed = .ok doc) :
    select file empty old a = .install ⟨some s,doc.data⟩ doc.quotedIgnored := by
  simp [select,evaluate,live,checked,read,Pure.crSkip,different,still,parsed]

theorem parse_failure (file : String) (empty : α) (old : Cache α) (a : Attempt α) (s : String)
    (live : a.closedAtEntry = false) (checked : a.checked = .ok ()) (read : a.read = .ok s)
    (different : some s ≠ old.text) (still : a.closedAfterRead = false) (bad : a.parsed = .error err) :
    select file empty old a = .rejected (diagnostic file err) := by
  simp [select,evaluate,live,checked,read,Pure.crSkip,different,still,bad]

theorem rejected_atomic (file : String) (empty : α) (delta : α → α → List (Space × String))
    (old : Cache α) (a : Attempt α) (rejected : select file empty old a = .rejected err) :
    refresh file empty delta old a = ⟨old,[],[.failed failureHeading file,.error err]⟩ := by
  simp [refresh,rejected,publish]

theorem posix_rejected (file : String) (empty : α) (delta : α → α → List (Space × String))
    (old : Cache α) (a : Attempt α) (mode : Nat) (canonical : Except Diagnostic Unit)
    (live : a.closedAtEntry = false) (bits : mode &&& groupOtherMask ≠ 0) :
    let err : Diagnostic := ⟨"Error",modeMessage file (String.ofList (Nat.toDigits 8 (mode &&& 511)))⟩
    let guarded := {a with checked := checkMode file false (.ok mode) canonical}
    refresh file empty delta old guarded = ⟨old,[],[.failed failureHeading file,.error err]⟩ := by
  dsimp only
  apply rejected_atomic
  exact mode_failure _ _ _ _ live (by simp [checkMode,bits])

theorem syntax_message_public (file : String) (i j : Issue) (xs ys : List Issue)
    (publicParts : ((i::xs).map Issue.publicPart) = ((j::ys).map Issue.publicPart)) :
    diagnostic file (.syntax i xs) = diagnostic file (.syntax j ys) := by
  change Diagnostic.mk _ (syntaxMessage file ((i::xs).map (renderPart ∘ Issue.publicPart))) =
    Diagnostic.mk _ (syntaxMessage file ((j::ys).map (renderPart ∘ Issue.publicPart)))
  rw [← List.map_map,← List.map_map,publicParts]

/-- Hold the cached snapshot and filename fixed, allow different newly read
    bytes (decoded as UTF-8), parser messages and ending positions. Only the
    ordered codes and first positions need agree for syntax failures. -/
theorem syntax_noninterference (file : String) (empty : α) (delta : α → α → List (Space × String))
    (old : Cache α) (left right : String) (i j : Issue) (xs ys : List Issue)
    (freshL : some left ≠ old.text) (freshR : some right ≠ old.text)
    (same : ((i::xs).map Issue.publicPart) = ((j::ys).map Issue.publicPart)) :
    refresh file empty delta old ⟨false,.ok (),.ok left,false,.error (.syntax i xs)⟩ =
    refresh file empty delta old ⟨false,.ok (),.ok right,false,.error (.syntax j ys)⟩ := by
  simp [refresh,select,evaluate,Pure.crSkip,freshL,freshR,syntax_message_public file i j xs ys same]

/-- Cache contents after any finite series of serialized watcher refreshes. -/
def finalCache (file : String) (empty : α) (delta : α → α → List (Space × String)) :
    Cache α → List (Attempt α) → Cache α
  | old,[] => old
  | old,a::as => finalCache file empty delta (refresh file empty delta old a).cache as

def installs (file : String) (empty : α) (old : Cache α) : List (Attempt α) → List (Cache α)
  | [] => []
  | a::as =>
    match select file empty old a with
    | .install next _ => next :: installs file empty next as
    | _ => installs file empty old as

theorem last_installed (file : String) (empty : α) (delta : α → α → List (Space × String))
    (old : Cache α) (history : List (Attempt α)) :
    finalCache file empty delta old history = ((installs file empty old history).getLast?).getD old := by
  induction history generalizing old with
  | nil => rfl
  | cons a as ih =>
    cases chosen : select file empty old a with
    | idle => simp [finalCache,installs,refresh,chosen,publish,ih]
    | rejected err => simp [finalCache,installs,refresh,chosen,publish,ih]
    | install next ignored =>
      simp only [finalCache,installs,refresh,chosen,publish,ih]
      cases installs file empty next as with
      | nil => rfl
      | cons x xs =>
        simp only [List.getLast?_cons_cons]
        induction xs generalizing x with
        | nil => rfl
        | cons y ys ih => exact ih y

theorem rejected_retry (file : String) (empty : α) (delta : α → α → List (Space × String))
    (old : Cache α) (a : Attempt α) (rest : List (Attempt α))
    (failed : select file empty old a = .rejected err) :
    finalCache file empty delta old (a::rest) = finalCache file empty delta old rest := by
  simp [finalCache,rejected_atomic file empty delta old a failed]

structure Records where
  refs : Snapshot String
  records : Snapshot RecordEquality.Tree

def recordDelta (h : RecordEquality.Heap) (p q : Records) :=
  StockEvents.notices (RecordEquality.compareRecord h) p.refs q.refs p.records q.records

theorem installed_record_iff (file : String) (empty : Records) (h : RecordEquality.Heap)
    (old next : Cache Records) (a : Attempt Records) (k : String)
    (selected : select file empty old a = .install next keys) :
    (.record,k) ∈ (refresh file empty (recordDelta h) old a).notices ↔
      (k ∈ old.data.records.keys ∨ k ∈ next.data.records.keys) ∧
      ¬ RecordEquality.Matches h (((old.data.records.get k).getD (.scalar .undef rfl)))
        (((next.data.records.get k).map RecordEquality.Tree.root).getD .undef) := by
  simp only [refresh,selected,publish,recordDelta]
  exact RecordEquality.record_notice_iff ..

end HarnessSecurity.CredentialRefresh
