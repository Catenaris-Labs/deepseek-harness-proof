import CredentialRefresh
import CredentialRpc
import SecretFile
import «CredentialRefFileProgram.types»

namespace HarnessSecurity.CredentialRefFile
open CredentialRefresh Pure

/-- Input after YAML.toJS. For a rejected non-string the diagnostic does not
    inspect its representation (including nested strings). -/
inductive Cell where
  | text (value : String)
  | other (privatePayload : String)
  deriving Repr

inductive Shape | nonempty | empty | wrongType deriving DecidableEq, Repr

def Cell.shape : Cell → Shape
  | .text v => if v.isEmpty then .empty else .nonempty
  | .other _ => .wrongType

def Cell.raw : Cell → String
  | .text s | .other s => s

abbrev Rows := List (String × Cell)
abbrev Store := List (String × String)

inductive Section where
  | absent | nullValue | malformed (privatePayload : String) | mapping (rows : Rows)
  deriving Repr

def issue (file key : String) (s : Shape) : Option Diagnostic :=
  let tag := if s = .wrongType then "other" else "string"
  let size := if s = .empty then 0 else 1
  match rfClassify (CredentialRpc.validRef key) tag size with
  | "name" => some ⟨rfNameClass,rfNameMessage key⟩
  | "type" => some ⟨rfTypeClass,rfTypeMessage key file⟩
  | "empty" => some ⟨rfEmptyClass,rfEmptyMessage key file⟩
  | _ => none

theorem entry_admitted_iff (file key : String) (cell : Cell) :
    issue file key cell.shape = none ↔
      CredentialRpc.validRef key = true ∧ ∃ v, cell = .text v ∧ v.isEmpty = false := by
  cases h : CredentialRpc.validRef key <;> cases cell with
  | other s => simp [Cell.shape,issue,h,rfClassify]
  | text v => cases e : v.isEmpty <;> simp_all [Cell.shape,issue,rfClassify]

def parseRows (file : String) : Rows → Except Diagnostic Store
  | [] => .ok []
  | (key,cell) :: tail =>
    match issue file key cell.shape with
    | some err => .error err
    | none => (parseRows file tail).map ((key,cell.raw) :: ·)

def parse (file : String) : Section → Except Diagnostic Store
  | .absent | .nullValue => .ok []
  | .malformed _ => .error ⟨rfSectionClass,rfSectionMessage file⟩
  | .mapping rs => parseRows file rs

def publicRows (rows : Rows) := rows.map (fun (key,c) => (key,c.shape))

/-- Only the ordered names and validation categories influence rejection.
    The section-level mapping error does not even expose the non-map type. -/
def publicError (file : String) : Option (List (String × Shape)) → Option Diagnostic
  | none => some ⟨rfSectionClass,rfSectionMessage file⟩
  | some rs => rs.findSome? (fun (key,s) => issue file key s)

def visible : Section → Option (List (String × Shape))
  | .mapping rs => some (publicRows rs)
  | .malformed _ => none
  | _ => some []

def values (rows : Rows) := rows.map (fun (key,c) => (key,c.raw))

private theorem scan (file : String) (rows : Rows) :
    parseRows file rows = match publicError file (some (publicRows rows)) with
      | some e => .error e | none => .ok (values rows) := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rcases row with ⟨key,c⟩
    cases found : issue file key c.shape with
    | some e => simp [parseRows,publicError,publicRows,found]
    | none =>
      have skip : publicError file (some (publicRows ((key,c)::tail))) = publicError file (some (publicRows tail)) := by
        simp [publicError,publicRows,found]
      rw [skip,parseRows,found,ih]
      cases publicError file (some (publicRows tail)) <;> rfl

theorem first_refusal (file : String) (s : Section) (err : Diagnostic) :
    parse file s = .error err ↔ publicError file (visible s) = some err := by
  cases s with
  | mapping rows =>
    rw [parse,scan,visible]
    cases publicError file (some (publicRows rows)) <;> simp
  | _ => simp [parse,visible,publicError]

theorem first_bad_ignores_tail (file key : String) (c : Cell) (pre tail : Rows)
    (clear : publicError file (some (publicRows pre)) = none) (bad : issue file key c.shape = some err) :
    parse file (.mapping (pre ++ (key,c) :: tail)) = .error err := by
  apply (first_refusal ..).mpr
  simpa [visible,publicError,publicRows,List.findSome?_append,bad] using
    congrArg (fun x : Option Diagnostic => x.orElse (fun _ => some err)) clear

theorem accepted_values (file : String) (rows : Rows) (ok : publicError file (some (publicRows rows)) = none) :
    parse file (.mapping rows) = .ok (values rows) := by simp [parse,scan,ok]

/-- A valid v1 outer mapping with valid records and a fresh text read. The
    YAML decoder, record section and other top-level fields are separate
    inputs. The cache here projects just the refs half of the full document. -/
def attempt (file text : String) (refs : Section) : Attempt Store :=
  ⟨false,.ok (),.ok text,false,match parse file refs with
    | .error err => .error (.other err) | .ok rs => .ok ⟨rs,[]⟩⟩

theorem rejected_refresh (file text : String) (old : Cache Store) (s : Section)
    (delta : Store → Store → List (StockEvents.Space × String))
    (fresh : some text ≠ old.text) (reported : publicError file (visible s) = some err) :
    refresh file [] delta old (attempt file text s) =
      ⟨old,[],[.failed CredentialRefreshData.failureHeading file,.error err]⟩ := by
  have refused := (first_refusal file s err).mpr reported
  apply rejected_atomic
  exact parse_failure (err := .other err) file [] old (attempt file text s) text rfl rfl rfl fresh rfl
    (by simp [attempt,refused])

theorem accepted_refresh (file text : String) (old : Cache Store) (rows : Rows)
    (fresh : some text ≠ old.text) (accepted : publicError file (some (publicRows rows)) = none) :
    select file [] old (attempt file text (.mapping rows)) = .install ⟨some text, values rows⟩ [] := by
  apply parsed_installs (doc := ⟨values rows,[]⟩) file [] old (attempt file text (.mapping rows)) text rfl rfl rfl fresh rfl
  simp [attempt,accepted_values _ _ accepted]

def snapshot (rs : Store) : StockEvents.Snapshot String := ⟨rs.map Prod.fst, fun k => rs.lookup k⟩

def changes (before after : Store) : List (StockEvents.Space × String) :=
  (StockEvents.changed (· == ·) (snapshot before) (snapshot after)).map (StockEvents.Space.reference, ·)

def entry (rs : Store) (key : String) (env : Option Credentials.Units)
    (fallback : Option (String × Credentials.Units)) : Credentials.StoreEntry :=
  ⟨(rs.lookup key).map (fun v => v.toList.map Char.toNat),env,fallback⟩

def readback (file text : String) (old : Cache Store) (s : Section) (key : String)
    (env : Option Credentials.Units) (fallback : Option (String × Credentials.Units)) :=
  let out := refresh file [] changes old (attempt file text s)
  (out.notices, Credentials.describe (entry out.cache.data key env fallback))

theorem accepted_readback (file text : String) (old : Cache Store) (rows : Rows) (key : String)
    (env : Option Credentials.Units) (fallback : Option (String × Credentials.Units))
    (fresh : some text ≠ old.text) (ok : publicError file (some (publicRows rows)) = none) :
    readback file text old (.mapping rows) key env fallback =
      (changes old.data (values rows), Credentials.publicInfo
        (Credentials.publicInput (entry (values rows) key env fallback))) := by
  simp only [readback,refresh,accepted_refresh file text old rows fresh ok,publish,Credentials.local_view_factors]

/-- Two successful reloads may have different secrets, disk text and prior
    caches. The visible events depend on the ordered names and which values
    changed. The settings badge for the requested name additionally releases
    source and the store's declared mask. -/
theorem accepted_readback_private (file left right key : String) (a b : Rows) (l r : Cache Store)
    (le re : Option Credentials.Units) (lf rf : Option (String × Credentials.Units))
    (freshL : some left ≠ l.text) (freshR : some right ≠ r.text)
    (okL : publicError file (some (publicRows a)) = none) (okR : publicError file (some (publicRows b)) = none)
    (oldOrder : (snapshot l.data).keys = (snapshot r.data).keys)
    (newOrder : (snapshot (values a)).keys = (snapshot (values b)).keys)
    (sameChanges : ∀ k ∈ (snapshot l.data).keys ++ (snapshot (values a)).keys,
      (l.data.lookup k == (values a).lookup k) = (r.data.lookup k == (values b).lookup k))
    (mask : Credentials.publicInput (entry (values a) key le lf) = Credentials.publicInput (entry (values b) key re rf)) :
    readback file left l (.mapping a) key le lf = readback file right r (.mapping b) key re rf := by
  have delta := StockEvents.changed_invariant (· == ·) (· == ·) _ _ _ _ oldOrder newOrder sameChanges
  simp only [accepted_readback file left l a key le lf freshL okL,accepted_readback file right r b key re rf freshR okR,
    mask,changes,delta]

/-- Inside the acquired writer lock, awaiting reconciliation precedes
    lookup, rendering, replacement and notification. The renderer and OS
    outcome on the admitted branches remain those of SecretFile.mutation. -/
def lockedWrite (file parent ref : String) (unset : Bool) (old : Cache Store) (a : Attempt Store)
    (context : Cache Store → SecretFile.Context) (host : SecretFile.Host) :
    Except Diagnostic SecretFile.Evidence :=
  let edit := fun (cache : Cache Store) =>
    SecretFile.mutation (.ref unset (cache.data.lookup ref).isSome) parent file
      {context cache with ready := true} host
  match select file [] old a with
  | .rejected err => .error err
  | .idle => .ok (edit old)
  | .install next _ => .ok (edit next)

theorem rejected_locked_write (file parent ref text : String) (old : Cache Store) (s : Section)
    (unset : Bool) (context : Cache Store → SecretFile.Context) (host : SecretFile.Host)
    (fresh : some text ≠ old.text) (bad : publicError file (visible s) = some err) :
    lockedWrite file parent ref unset old (attempt file text s) context host = .error err := by
  have rejected := parse_failure (err := .other err) file [] old (attempt file text s) text rfl rfl rfl fresh rfl
    (by simp [attempt,(first_refusal file s err).mpr bad])
  simp [lockedWrite,rejected,diagnostic]

theorem accepted_locked_write (file parent ref text : String) (old : Cache Store) (rows : Rows)
    (unset : Bool) (context : Cache Store → SecretFile.Context) (host : SecretFile.Host)
    (fresh : some text ≠ old.text) (ok : publicError file (some (publicRows rows)) = none) :
    let next : Cache Store := ⟨some text,values rows⟩
    lockedWrite file parent ref unset old (attempt file text (.mapping rows)) context host =
      .ok (SecretFile.mutation (.ref unset (next.data.lookup ref).isSome) parent file
        {context next with ready := true} host) := by
  simp only [lockedWrite,accepted_refresh file text old rows fresh ok]

/-- Normal lock release after a rejecting reconciliation propagates that
    parse error through the local write to the controller's refusal branch.
    None below means reconciliation succeeded; later write errors are separate. -/
def reconcileMessage (file : String) (s : Section) : Option String :=
  match parse file s with | .error e => some e.message | .ok _ => none

/-- References in a decoded mapping may have come from a YAML alias. The
    in-place editor instead sees the original node while walking [refs,ref].
    These are the three forms for an admitted reference section in a
    version-1 root mapping with ordinary string keys. -/
inductive EditNode | missing | collection | scalarOrAlias deriving DecidableEq

/-- Error projection through reconciliation and the YAML path step. Other
    renderer, persistence and lock-release operations are assumed to succeed. -/
def editMessage (file ref : String) (s : Section) (node : EditNode) (unset : Bool) : Option String :=
  match parse file s with
  | .error err => some err.message
  | .ok rows =>
    if unset && (rows.lookup ref).isNone then none
    else if node = .scalarOrAlias then some (if unset then rfDeletePathError ref else rfSetPathError ref)
    else none

theorem explicit_null_set_rejected (file ref : String) :
    editMessage file ref .nullValue .scalarOrAlias false = some (rfSetPathError ref) := rfl

theorem explicit_null_unset_idle (file ref : String) :
    editMessage file ref .nullValue .scalarOrAlias true = none := rfl

theorem admitted_alias_refusal (file ref : String) (rows : Rows) (unset : Bool)
    (ok : publicError file (some (publicRows rows)) = none) (hit : ((values rows).lookup ref).isSome = true) :
    editMessage file ref (.mapping rows) .scalarOrAlias unset =
      some (if unset then rfDeletePathError ref else rfSetPathError ref) := by
  cases h : (values rows).lookup ref <;> simp_all [editMessage,accepted_values _ _ ok]

/-- On a failed locked set, neither the subsequent renderer/OS behavior
    nor any post-write diagnostic is needed to determine the RPC reply. -/
theorem locked_set_reply (file parent ref text id newValue : String) (old : Cache Store)
    (s : Section) (context : Cache Store → SecretFile.Context) (host : SecretFile.Host)
    (later : SecretFile.Evidence → Option String) (valid : CredentialRpc.validRef ref = true)
    (nonempty : newValue.isEmpty = false) (fresh : some text ≠ old.text)
    (bad : publicError file (visible s) = some err) :
    let failure := match lockedWrite file parent ref false old (attempt file text s) context host with
      | .error e => some e.message | .ok evidence => later evidence
    let reason := CredentialRpc.reason ref (.set newValue) true failure
    (CredentialRpc.wire id reason).text = (CredentialRpc.wire id
      (some ⟨CredentialRpcData.rejected,err.message,AccountWire.object [("ref",AccountWire.str ref)]⟩)).text ∧
      CredentialRpc.modelsMessage reason = some err.message := by
  simp only [rejected_locked_write file parent ref text old s false context host fresh bad,
    CredentialRpc.refused_set ref newValue err.message valid nonempty,CredentialRpc.modelsMessage]
  exact ⟨True.intro,rfl⟩

theorem rpc_refusal_private (file ref id left right : String) (a b : Section)
    (same : visible a = visible b) (bad : publicError file (visible a) = some err)
    (shape : left.isEmpty = right.isEmpty) :
    let l := CredentialRpc.reason ref (.set left) true (reconcileMessage file a)
    let r := CredentialRpc.reason ref (.set right) true (reconcileMessage file b)
    (CredentialRpc.wire id l).text.toUTF8 = (CredentialRpc.wire id r).text.toUTF8 ∧
      CredentialRpc.modelsMessage l = CredentialRpc.modelsMessage r := by
  have la := (first_refusal file a err).mpr bad
  have rb := (first_refusal file b err).mpr (same ▸ bad)
  simpa only [reconcileMessage,la,rb] using
    CredentialRpc.wire_and_models_substitution ref id left right true (some err.message) shape

end HarnessSecurity.CredentialRefFile
