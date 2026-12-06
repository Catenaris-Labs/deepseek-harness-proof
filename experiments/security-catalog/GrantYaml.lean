import SignInAccountUse
import «GrantYamlProgram.types»

namespace HarnessSecurity.GrantYaml
open Pure SignInExchange

inductive Style | plain | single | double deriving DecidableEq, Repr

private def unsignedPart : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def asciiDigit (c : Char) := '0' ≤ c && c ≤ '9'
private def allDigits (p : Char → Bool) (cs : List Char) := !cs.isEmpty && cs.all p

/-- Union of the core schema's decimal int, float and exponential forms.
    Only acceptance as a non-string is needed; no numeric conversion occurs. -/
private def decimal (s : List Char) : Bool := Id.run do
  let xs := unsignedPart s
  let whole := xs.takeWhile asciiDigit
  let rest := xs.dropWhile asciiDigit
  let (fraction,tail_) := match rest with
    | '.' :: cs => (cs.takeWhile asciiDigit,cs.dropWhile asciiDigit)
    | cs => ([],cs)
  if whole.isEmpty && fraction.isEmpty then return false
  match tail_ with
  | [] => return true
  | 'e' :: cs | 'E' :: cs => return allDigits asciiDigit (unsignedPart cs)
  | _ => return false

def defaultTag (s : String) :=
  yamlWordTag s || (match s.toList with
    | '0' :: 'o' :: cs => allDigits (fun c => '0' ≤ c && c ≤ '7') cs
    | '0' :: 'x' :: cs => allDigits (fun c => asciiDigit c || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')) cs
    | cs => decimal cs)

/-- No spaces, line breaks or controls occur in a login token. The same default
    schema's test is used to avoid implicit non-string tags on writing and to
    resolve plain scalars on reading. It can be any predicate in the proof. -/
def choose (typed : String → Bool) (flow : Bool) (s : String) : Style :=
  let cs := s.toList
  let first := cs.headD ' '
  if typed s || yamlLeadingIndicator first.toNat || (flow && cs.any (fun c => yamlFlowDelimiter c.toNat)) ||
      s = "-" || s = "?" || cs.getLast? == some ':' then
    if cs.contains '"' && !cs.contains '\'' then .single else .double
  else .plain

def atom (c : Char) : List Char := if yamlQuotedEscape c.toNat then ['\\',c] else [c]

private def singleBody (cs : List Char) := cs.flatMap fun c => if c = '\'' then ['\'','\''] else [c]

private def singleRead : List Char → List Char
  | [] => []
  | '\'' :: '\'' :: xs => '\'' :: singleRead xs
  | c :: xs => c :: singleRead xs

private theorem single_round (xs : List Char) : singleRead (singleBody xs) = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    by_cases q : c = '\''
    · subst c; simpa [singleBody,singleRead] using ih
    · simp [singleBody,q] at ih ⊢
      cases h : List.flatMap _ cs <;> simp_all [singleRead]

/-- Positions are boundaries before the next input character (and after the
    last character). A JSON escape always remains a single encoded atom. -/
def emitDouble (marks : Nat → Bool) (indent : Nat) (pos : Nat) : List Char → List Char
  | [] => if marks pos then ['\\','\n'] ++ List.replicate indent ' ' else []
  | c :: cs => (if marks pos then ['\\','\n'] ++ List.replicate indent ' ' else []) ++
      atom c ++ emitDouble marks indent (pos+1) cs

inductive Mode | text | escaped | indentation deriving DecidableEq

private def readDouble : Mode → List Char → Option (List Char)
  | .escaped, [] => none
  | _, [] => some []
  | .escaped, c :: cs =>
    if c = '\n' then readDouble .indentation cs
    else if yamlQuotedEscape c.toNat then (readDouble .text cs).map (c :: ·) else none
  | .text, c :: cs =>
    if c = '\\' then readDouble .escaped cs
    else if signInTokenChar c.toNat && c != '"' then (readDouble .text cs).map (c :: ·) else none
  | .indentation, c :: cs =>
    if c = ' ' || c = '\t' then readDouble .indentation cs
    else if c = '\\' then readDouble .escaped cs
    else if signInTokenChar c.toNat && c != '"' then (readDouble .text cs).map (c :: ·) else none

private theorem skip_indent (n : Nat) (tail : List Char) :
    readDouble .indentation (List.replicate n ' ' ++ tail) = readDouble .indentation tail := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,readDouble] using ih

private theorem after_atom (m : Mode) (allowed : m ≠ .escaped) (c : Char) (good : signInTokenChar c.toNat)
    (tail : List Char) :
    readDouble m (atom c ++ tail) = (readDouble .text tail).map (c :: ·) := by
  have low : 33 ≤ c.toNat := by simp [signInTokenChar] at good; exact_mod_cast good.1
  have space : c ≠ ' ' := by intro h; subst c; contradiction
  have tab : c ≠ '\t' := by intro h; subst c; contradiction
  have nl : c ≠ '\n' := by intro h; subst c; contradiction
  by_cases slash : c = '\\'
  · subst c; cases m <;> simp_all [atom,readDouble,yamlQuotedEscape,Char.toNat]
  by_cases quote : c = '"'
  · subst c; cases m <;> simp_all [atom,readDouble,yamlQuotedEscape,Char.toNat]
  have esc : yamlQuotedEscape c.toNat = false := by
    simp [yamlQuotedEscape]
    constructor <;> intro eq
    · apply quote; apply Char.toNat_inj.mp; exact_mod_cast eq
    · apply slash; apply Char.toNat_inj.mp; exact_mod_cast eq
  cases m <;> simp_all [atom,readDouble]

private theorem double_round (marks : Nat → Bool) (indent pos : Nat) (xs : List Char)
    (good : ∀ c ∈ xs, signInTokenChar c.toNat = true) (m : Mode) (allowed : m ≠ .escaped) :
    readDouble m (emitDouble marks indent pos xs) = some xs := by
  induction xs generalizing pos m with
  | nil =>
    have empty : readDouble .indentation (List.replicate indent ' ') = some [] := by
      calc
        _ = readDouble .indentation [] := by simpa only [List.append_nil] using skip_indent indent []
        _ = some [] := by simp [readDouble]
    cases m <;> cases h : marks pos <;> simp_all [emitDouble,readDouble]
  | cons c cs ih =>
    have head := good c List.mem_cons_self
    have tail (k) := ih (pos := pos+1) (fun x hx => good x (List.mem_cons_of_mem _ hx)) k
    cases h : marks pos with
    | false => simp [emitDouble,h,after_atom m allowed c head,tail .text (by decide)]
    | true =>
      cases m <;> simp_all [emitDouble,List.append_assoc,readDouble,skip_indent,after_atom]

def render (sty : Style) (marks : Nat → Bool) (indent : Nat) (s : String) : String :=
  String.ofList <| match sty with
  | .plain => s.toList
  | .single => '\'' :: singleBody s.toList ++ ['\'']
  | .double => '"' :: emitDouble marks indent 0 s.toList ++ ['"']

private def unquote (q : Char) : List Char → Option (List Char)
  | [] => none
  | c :: cs => if c = q && cs.getLast? == some q then some cs.dropLast else none

/-- Input is the scalar source span classified by the YAML lexer. Decode just
    the language emitted for login tokens, including escaped continuations. -/
def decode (typed : String → Bool) (sty : Style) (text : String) : Option String :=
  match sty with
  | .plain => if typed text then none else some text
  | .single => return String.ofList (singleRead (← unquote '\'' text.toList))
  | .double => do
    let body ← unquote '"' text.toList
    return String.ofList (← readDouble .text body)

theorem scalar_roundtrip (typed : String → Bool) (flow : Bool) (marks : Nat → Bool) (indent : Nat)
    (token : String) (ok : tokenOK token = true) :
    let sty := choose typed flow token
    decode typed sty (render sty marks indent token) = some token := by
  have good : ∀ c ∈ token.toList, signInTokenChar c.toNat = true := by simp [tokenOK] at ok; exact ok.2
  dsimp only [choose]
  split
  · split <;> simp [decode,render,unquote,single_round,double_round marks indent 0 _ good .text (by decide)]
  · rename_i h
    have noTag : typed token = false := by simp at h; tauto
    simp [decode,render,noTag]

/-- A fold point is immediately before the current escaped atom, or before
    the preceding atom when the current one is a literal. Offsets in the JS
    loop refer to the last byte of the escaped atom it just consumed. -/
theorem fold_cut_boundary (pos lastStart lastEnd : Int) (currentEsc previousEsc : Bool)
    (history : if previousEsc then lastEnd = pos - 1 ∧ lastStart = pos - 2 else lastEnd ≤ pos - 2) :
    yamlFoldCut (if currentEsc then pos+1 else pos) (if currentEsc then pos+1 else lastEnd)
      (if currentEsc then pos else lastStart) =
      if currentEsc then pos-1 else if previousEsc then pos-3 else pos-2 := by
  cases currentEsc <;> cases previousEsc <;> simp_all [yamlFoldCut] <;> omega

/-- All candidate offsets encountered after the opening quote have the
    boundary interpretation used by scan, including steps below the width
    threshold where the native loop does not actually emit a fold. -/
def BoundaryTrace (pos lastStart lastEnd : Int) (previous : Bool) : List Bool → Prop
  | [] => True
  | escaped :: rest =>
    let last := if escaped then pos+1 else pos
    let start := if escaped then pos else lastStart
    let stop := if escaped then pos+1 else lastEnd
    yamlFoldCut last stop start = (if escaped then pos-1 else if previous then pos-3 else pos-2) ∧
    BoundaryTrace (last+1) start stop escaped rest

private theorem trace_from (xs : List Bool) (pos start stop : Int) (previous : Bool)
    (history : if previous then stop = pos-1 ∧ start = pos-2 else stop ≤ pos-2) :
    BoundaryTrace pos start stop previous xs := by
  induction xs generalizing pos start stop previous with
  | nil => trivial
  | cons escaped rest ih =>
    refine ⟨fold_cut_boundary pos start stop escaped previous history, ih _ _ _ _ ?_⟩
    cases previous <;> cases escaped <;> simp_all <;> omega

theorem all_fold_offsets (token : String) :
    BoundaryTrace 1 (-1) (-1) false (token.toList.map (fun c => yamlQuotedEscape c.toNat) ++ [false]) :=
  trace_from _ _ _ _ _ (by decide)

/-- Scan JSON atoms, including the outer one-byte quote on each end. n is
    the index in that list. Body boundaries start at zero after the opener. -/
private def scan (step : Int) (n : Nat) (pos limit escStart escEnd : Int)
    (previousCuts : List Int) (marks : List Nat) : List Bool → List Nat
  | [] => marks
  | escaped :: xs =>
    let last := if escaped then pos + 1 else pos
    let start := if escaped then pos else escStart
    let stop := if escaped then last else escEnd
    if last < limit then scan step (n+1) (last+1) limit start stop previousCuts marks xs else
      let cut := yamlFoldCut last stop start
      if previousCuts.contains cut then [] else
        let gap := if escaped then n-1 else n-2
        scan step (n+1) (last+1) (cut+step) start stop (cut::previousCuts) (gap::marks) xs

/-- Default yaml lineWidth=80/minContentWidth=20. An initial layout newline
    before the opening quote is outside the concrete scalar token span. -/
def foldMarks (indent : Nat) (atStart : Option Nat) (token : String) : List Nat := Id.run do
  let atoms := false :: token.toList.map (fun c => yamlQuotedEscape c.toNat) ++ [false]
  let step := max (21 : Int) (81 - indent)
  let size := atoms.length + (atoms.filter id).length
  if (size : Int) ≤ step then return []
  let limit := 80 - (match atStart with | some n => if n ≤ 60 then (n : Int) else indent | none => indent)
  return scan step 0 0 limit (-1) (-1) [] [] atoms

def scalarText (typed : String → Bool) (flow : Bool) (indent : Nat) (atStart : Option Nat) (token : String) :=
  let sty := choose typed flow token
  render sty (foldMarks indent atStart token).contains indent token

theorem emitted_token (typed : String → Bool) (flow : Bool) (indent : Nat) (atStart : Option Nat)
    (token : String) (ok : tokenOK token = true) :
    decode typed (choose typed flow token) (scalarText typed flow indent atStart token) = some token :=
  scalar_roundtrip typed flow _ indent token ok

/-- The rest of the decoded document must still yield the stock grant fields.
    The token field uses the scalar decoder, without a separate assumption
    equating the parsed value with the original login token. -/
theorem reopened_header (typed : String → Bool) (flow : Bool) (indent : Nat) (atStart : Option Nat)
    (token : String) (accepted : tokenOK token = true)
    (heap : CredentialRecordFile.Heap n) (quote : CredentialRecordFile.Val n → String) (file : String)
    (root payload : CredentialRecordFile.Val n) (rows : CredentialRecordFile.Store n)
    (props : List (String × CredentialRecordFile.Val n))
    (parsed : CredentialRecordFile.parse heap quote file root = .ok rows)
    (key : rows.lookup signInKey = some (.grant payload))
    (node : CredentialRecordFile.mapping heap payload = some props)
    (version : props.lookup "version" = some (.number 0x3ff0000000000000))
    (issuer : props.lookup "issuer" = some (.text AccountRoute.platform))
    (field : props.lookup "token" = (decode typed (choose typed flow token)
      (scalarText typed flow indent atStart token)).map CredentialRecordFile.Val.text)
    (op : AccountRoute.Op) (args : AccountRoute.Arguments) :
    (SignInAccountUse.wireCall heap quote file root op args true).map Prod.snd = some token := by
  rw [emitted_token _ _ _ _ _ accepted] at field
  have nonempty : token.isEmpty = false := by simp [tokenOK] at accepted; simpa using accepted.1
  exact (SignInAccountUse.wire_value_iff ..).mpr ⟨rfl,rows,payload,props,token,parsed,key,node,version,issuer,
    field,nonempty,(SignInAccountUse.runtime_header_exact _ accepted).1⟩

end HarnessSecurity.GrantYaml
