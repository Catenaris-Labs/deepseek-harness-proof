import PiPrint
import PiCheckOutput
import «PiAuthDiagnosticProgram.types»

namespace HarnessSecurity.PiAuthDiagnostic
open PiPrint

inductive Thrown where
  | ordinary (detail : String)
  | commandError (message : String)
  deriving Repr, DecidableEq

def Thrown.message (e : Thrown) (parse : Bool) : String :=
  let format := if parse then Pure.pdParseMessage else Pure.pdRuntimeMessage
  match e with | .ordinary s => format false s | .commandError s => format true s

/-- At the catch site, tagging uses instanceof AuthCommandError. A stock
    ModelsError carrying arbitrary cause text is an ordinary exception. -/
theorem ordinary_hidden (a b : String) (parse : Bool) :
    (Thrown.ordinary a).message parse = (Thrown.ordinary b).message parse := by cases parse <;> rfl

inductive Event where
  | failed (e : Thrown) | returned (auth : PiShare.Auth)

structure TryRead where
  target : Target
  event : Event

def TryRead.project (t : TryRead) : Attempt :=
  ⟨t.target,match t.event with | .failed _ => .rejected | .returned a => .result a⟩

def scan (k : Kind) (rows : Listing) : List TryRead → Except Thrown (List (Target × String))
  | [] => .ok []
  | t :: rest => if PiPrint.eligible k rows t.target.owner then match t.event with
    | .failed e => .error e
    | .returned auth => (scan k rows rest).map fun tail =>
        ((value auth).map fun s => (t.target,s)).toList ++ tail
    else scan k rows rest

theorem scan_values (k : Kind) (rows : Listing) (reads : List TryRead) :
    (scan k rows reads).toOption = collect k rows (reads.map TryRead.project) := by
  induction reads with
  | nil => rfl
  | cons t rest ih =>
    cases t with | mk target event =>
      symm at ih
      cases e : PiPrint.eligible k rows target.owner <;> cases event <;>
        cases s : scan k rows rest <;>
        simp_all [scan,TryRead.project,collect,faults,contribution,guard,Except.toOption,Except.map]
      rename_i auth _
      cases value auth <;> simp

/-- The first failing eligible read owns the error; later replies are never awaited. -/
theorem failure_position (k : Kind) (rows : Listing) (reads : List TryRead) (e : Thrown) :
    scan k rows reads = .error e ↔ ∃ pre t post, reads = pre ++ t :: post ∧
      PiPrint.eligible k rows t.target.owner = true ∧ t.event = .failed e ∧
      ∀ u ∈ pre, PiPrint.eligible k rows u.target.owner = true → ∀ x, u.event ≠ .failed x := by
  induction reads with
  | nil => simp [scan]
  | cons a rest ih =>
    by_cases fault : PiPrint.eligible k rows a.target.owner = true ∧ ∃ x, a.event = .failed x
    · obtain ⟨ok,x,h⟩ := fault
      simp only [scan,ok,↓reduceIte,h,Except.error.injEq]
      constructor
      · rintro rfl; exact ⟨[],a,rest,rfl,ok,h,by simp⟩
      · rintro ⟨pre,t,post,eq,_,hit,safe⟩
        cases pre with
        | nil => simp at eq; obtain ⟨rfl,_⟩ := eq; simpa [h] using hit
        | cons b bs =>
          have same := (List.cons.inj eq).1
          subst b
          exact False.elim (safe a (by simp) ok x h)
    · have clean : PiPrint.eligible k rows a.target.owner = true → ∀ x, a.event ≠ .failed x := by grind
      have skip : scan k rows (a :: rest) = .error e ↔ scan k rows rest = .error e := by
        cases ok : PiPrint.eligible k rows a.target.owner <;> cases h : a.event <;> cases s : scan k rows rest <;>
          simp_all [scan,Except.map]
      rw [skip,ih]
      constructor
      · rintro ⟨pre,t,post,eq,ok,hit,safe⟩
        refine ⟨a::pre,t,post,by simp [eq],ok,hit,?_⟩
        intro u mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact clean
        · exact safe u old
      · rintro ⟨pre,t,post,eq,ok,hit,safe⟩
        cases pre with
        | nil =>
          simp at eq
          obtain ⟨rfl,_⟩ := eq
          exact False.elim (clean ok e hit)
        | cons b bs =>
          obtain ⟨_,tail⟩ := List.cons.inj eq
          exact ⟨bs,t,post,tail,ok,hit,fun u mem => safe u (List.mem_cons_of_mem _ mem)⟩

structure Styles where
  red : String → String
  dim : String → String

def plain : Styles := ⟨id,id⟩
structure Diagnostic where
  lines : List String
  code : Int
  deriving Repr, DecidableEq

def Diagnostic.stderr (d : Diagnostic) := String.join (d.lines.map fun s => s ++ "\n")
def Diagnostic.observable (d : Diagnostic) := (d.stderr.toUTF8,d.code)

def caught (styles : Styles) (kind : String) (parse : Bool) (e : Thrown) : Diagnostic :=
  ⟨[styles.red (Pure.pdPrefix (e.message parse))], if parse then 1 else Pure.pdExit kind⟩

def unknown (styles : Styles) (app kind flag : String) : Diagnostic :=
  ⟨[styles.red (Pure.pdFlag flag (Pure.pdName kind)),styles.dim (Pure.pdUsage app (Pure.pdUsageFor kind app))],1⟩

/-- Stages before the print candidate loop or check block. The parser, flag
    iterator and runtime supply the indicated observations in source order. -/
structure Entry where
  parseFailure : Option Thrown := none
  unknownFlag : Option String := none
  diagnostics : List String := []
  printSetup : Option Thrown := none
  extra : Bool := false
  hasSelector : Bool := true

def preflight (styles : Styles) (app kind : String) (x : Entry) : Option Diagnostic := do
  if let some e := x.parseFailure then return caught styles kind true e
  if let some flag := x.unknownFlag then return unknown styles app kind flag
  let fail := fun msg => caught styles kind false (.commandError msg)
  if !x.diagnostics.isEmpty then return fail (String.intercalate "\n" x.diagnostics)
  if kind != "check" then
    if let some e := x.printSetup then return caught styles kind false e
  if x.extra then return fail Pure.pdExtra
  if !x.hasSelector then return fail (if kind = "check" then Pure.pdMissingCheck else Pure.pdMissingPrint)
  none

def noMatch (k : Kind) (rows : Listing) (specified : Bool) (first : Option String) : String :=
  let typ := first.bind fun id => if id.isEmpty then none else listed rows id
  let id := first.getD "undefined"
  if specified && k == .api && typ == some "oauth" then Pure.pdWrongApi id
  else if specified && k == .bearer && typ != some "oauth" then Pure.pdWrongBearer id
  else Pure.pdNoValue k.tag

def consume (styles : Styles) (k : Kind) (rows : Listing) (specified : Bool) (first : Option String)
    (outcome : Except Thrown (List String)) (writeError : Option Thrown) : Diagnostic :=
  let fail := caught styles k.tag false
  match outcome with
  | .error e => fail e
  | .ok [] => fail (.commandError (noMatch k rows specified first))
  | .ok [_] => writeError.elim ⟨[],0⟩ fail
  | .ok names => fail (.commandError (Pure.pdAmbiguous (String.intercalate ", " names)))

def evaluated (styles : Styles) (k : Kind) (rows : Listing) (specified : Bool)
    (history : List TryRead) (writeError : Option Thrown) : Diagnostic :=
  consume styles k rows specified (history.head?.map (·.target.owner))
    ((scan k rows history).map (List.map (·.1.owner))) writeError

/-- Selection errors precede any credential reads. For an explicit provider
    and model the resolver supplies its own public reason when it fails. -/
def selectedPrint (styles : Styles) (k : Kind) (rows : Listing) (provider : Option String)
    (model : String) (known : Bool) (resolutionError : Option String) (history : List TryRead)
    (writer : Option Thrown) : Diagnostic :=
  let fail := fun msg => caught styles k.tag false (.commandError msg)
  match provider with
  | some id => if !known then fail (Pure.pdUnknownProvider id)
    else resolutionError.elim (evaluated styles k rows true history writer) fail
  | none => if history.isEmpty then fail (Pure.pdNoModel model) else evaluated styles k rows false history writer

inductive Shape where | skip | fault (message : String) | hit (owner : String)
  deriving DecidableEq, Repr

def shapeOf (k : Kind) (rows : Listing) (t : TryRead) : Shape :=
  if PiPrint.eligible k rows t.target.owner then match t.event with
    | .failed e => .fault (e.message false)
    | .returned a => if (value a).isSome then .hit t.target.owner else .skip
  else .skip

def collectPublic : List Shape → Except String (List String)
  | [] => .ok []
  | .skip :: rest => collectPublic rest
  | .hit owner :: rest => (collectPublic rest).map (owner :: ·)
  | .fault msg :: _ => .error msg

def publicResult (o : Except Thrown (List (Target × String))) : Except String (List String) :=
  match o with | .error e => .error (e.message false) | .ok hits => .ok (hits.map (·.1.owner))

theorem scan_public (k : Kind) (rows : Listing) (hist : List TryRead) :
    publicResult (scan k rows hist) = collectPublic (hist.map (shapeOf k rows)) := by
  induction hist with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨target,event⟩
    cases e : PiPrint.eligible k rows target.owner
    · simpa [scan,shapeOf,e,collectPublic] using ih
    · cases event with
      | failed ex => simp [scan,shapeOf,e,collectPublic,publicResult]
      | returned auth =>
        symm at ih
        cases v : value auth <;> cases s : scan k rows rest <;>
          simp_all [scan,shapeOf,collectPublic,publicResult,Except.map]

theorem stderr_substitution (styles : Styles) (k : Kind) (rows : Listing) (specified : Bool)
    (a b : List TryRead) (writer : Option Thrown)
    (sameFirst : a.head?.map (·.target.owner) = b.head?.map (·.target.owner))
    (samePublic : a.map (shapeOf k rows) = b.map (shapeOf k rows)) :
    (evaluated styles k rows specified a writer).observable =
      (evaluated styles k rows specified b writer).observable := by
  have same : publicResult (scan k rows a) = publicResult (scan k rows b) := by
    rw [scan_public,scan_public,samePublic]
  cases x : scan k rows a <;> cases y : scan k rows b <;> simp [publicResult,x,y] at same
  · simp [evaluated,x,y,Except.map,consume,caught,same]
  · simp [evaluated,sameFirst,x,y,Except.map,same]

/-- Replace returned credential material and ordinary exception details. Public
    command diagnostics, provider identities and the kind of reply stay fixed. -/
def substitute (auth : PiShare.Auth → PiShare.Auth) (detail : String → String) (t : TryRead) : TryRead :=
  { t with event := match t.event with
    | .returned a => .returned (auth a)
    | .failed (.ordinary d) => .failed (.ordinary (detail d))
    | .failed (.commandError m) => .failed (.commandError m) }

theorem secrets_preserve_stderr (styles : Styles) (k : Kind) (rows : Listing) (specified : Bool)
    (history : List TryRead) (writer : Option Thrown) (auth : PiShare.Auth → PiShare.Auth)
    (detail : String → String) (present : ∀ a, (value (auth a)).isSome = (value a).isSome) :
    (evaluated styles k rows specified (history.map (substitute auth detail)) writer).observable =
      (evaluated styles k rows specified history writer).observable := by
  apply stderr_substitution
  · cases history <;> rfl
  · rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨target,event⟩ _
    cases event with
    | returned a => simp [shapeOf,substitute,present]
    | failed e => cases e <;> rfl

/-- Direct stock OAuth selection after the credential listing. A disappearing
    OAuth record yields an absent credential. An unsuccessful refresh or a
    post-refresh expiry rejection throws an ordinary exception. -/
def stockEvent (ended : PiRotation.Ended) (cancel : Bool) (detail : String) : Event :=
  if cancel then .failed (.ordinary detail) else match ended with
    | .noOAuth => .returned ⟨"",[]⟩
    | .failed | .short => .failed (.ordinary detail)
    | .obtained s => .returned ⟨s.access,[]⟩

def stockDiagnostic (ms : Option Float) (c : PiRotation.Call) (locked : Option PiOAuth.Stored)
    (cancel : Bool) (detail : String) :=
  evaluated plain .bearer [("openai","oauth")] true
    [⟨⟨"openai",none⟩,stockEvent (PiRotation.result (bearerCall ms c) locked) cancel detail⟩] none

open PiRotation in
theorem stored_but_too_short (ms : Option Float) (c : Call) (old : PiOAuth.Stored)
    (g : PiGrant.Grant) (damaged : Option PiOAuth.Stored) (detail : String)
    (ready : canStart (bearerCall ms c) = true)
    (before : c.beforeWriteOK = true) (afterOK : c.afterWriteOK = true) (writes : c.writeOK = true)
    (refresh : needs (bearerCall ms c).use c.lockedAt old = true)
    (grant : newGrant (bearerCall ms c) (some old) = some g)
    (short : postReject (bearerCall ms c).use c.postAt (memory g) = true) :
    nextDisk (bearerCall ms c) (some old) damaged = some (persisted g) ∧
    stockPrint ms c (some old) false = none ∧
    stockDiagnostic ms c (some old) false detail = ⟨["Error: Failed to resolve credential"],1⟩ := by
  have lock : wantsLock (bearerCall ms c) = true := by
    by_contra h
    simp [canStart,h] at ready
  have ended : result (bearerCall ms c) (some old) = .short := by
    have b : (bearerCall ms c).beforeWriteOK = true := before
    have a : (bearerCall ms c).afterWriteOK = true := afterOK
    have w : (bearerCall ms c).writeOK = true := writes
    change needs (bearerCall ms c).use (bearerCall ms c).lockedAt old = true at refresh
    change postReject (bearerCall ms c).use (bearerCall ms c).postAt (memory g) = true at short
    simp [result,lock,ready,b,a,w,refresh,grant,checkedPost,short]

  constructor
  · change (match (if c.beforeWriteOK then newGrant (bearerCall ms c) (some old) else none) with
      | none => some old | some v => if c.writeOK then some (persisted v) else damaged) = _
    simp [before,grant,writes]
  · constructor
    · simp [stockPrint,access,ended,tokenReply,output,collect,faults,PiPrint.eligible,listed,Kind.tag,Pure.ppSkip]
    · unfold stockDiagnostic
      rw [ended]
      rfl

/-- Check catches errors during runtime setup, status lookup and credential
    retrieval internally. Only failures escaping that block use the outer catch. -/
def checked (flags : PiCheckOutput.Flags) (c : PiCheckOutput.Checks) (s : String → PiCheckOutput.Material)
    (writer : Option Thrown) (styles : Styles) : Diagnostic :=
  writer.elim ⟨[],Pure.pcExit (PiCheckOutput.run flags c s).state.label⟩ (caught styles "check" false)

theorem checked_stderr (f : PiCheckOutput.Flags) (c : PiCheckOutput.Checks) (s : String → PiCheckOutput.Material)
    (styles : Styles) : (checked f c s none styles).stderr = "" := rfl

end HarnessSecurity.PiAuthDiagnostic
