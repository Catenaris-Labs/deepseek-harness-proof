import Model
import Lean.Data.Json
open Lean
namespace Unit44

attribute [local simp] Model.clipBudget

/-- Length of a retained prefix of ASCII text, given an available payload budget. -/
def retained (n limit : Nat) := Model.clipBudget limit n
theorem bounded (n limit : Nat) : retained n limit ≤ limit := Nat.min_le_right ..
theorem short_preserved (n limit : Nat) (h : n ≤ limit) : retained n limit = n := Nat.min_eq_left h
theorem overflows (n limit : Nat) (h : limit < n) : retained n limit < n := Nat.lt_of_le_of_lt (bounded n limit) h

/-- Model of a single text entry. The byte weight of a Unicode scalar is
    supplied by the encoder. Reserving terminal bytes leaves an ordered prefix. -/
def fitPrefix (weight : α → Nat) : Nat → List α → List α
  | _, [] => []
  | budget, x :: xs =>
    if weight x ≤ budget then x :: fitPrefix weight (budget - weight x) xs else []

theorem prefix_cost_bounded (weight : α → Nat) (xs : List α) (budget : Nat) :
    ((fitPrefix weight budget xs).map weight).sum ≤ budget := by
  induction xs generalizing budget with
  | nil => simp [fitPrefix]
  | cons x xs ih =>
    by_cases fits : weight x ≤ budget
    · simp [fitPrefix, fits]
      have := ih (budget - weight x)
      omega
    · simp [fitPrefix, fits]

theorem retained_in_original_order (weight : α → Nat) (xs : List α) (budget : Nat) :
    (fitPrefix weight budget xs).IsPrefix xs := by
  induction xs generalizing budget with
  | nil => simp [fitPrefix]
  | cons x xs ih =>
    by_cases fits : weight x ≤ budget
    · obtain ⟨tail, eq⟩ := ih (budget - weight x)
      exact ⟨tail, by simp [fitPrefix, fits, eq]⟩
    · simp [fitPrefix, fits]

def jsonWeight (c : Char) : Nat :=
  if ['"', '\\', '\n', '\r', '\t', Char.ofNat 8, Char.ofNat 12].contains c then 2
  else if c.toNat < 32 then 6 else c.utf8Size

def budgetedText (cap terminalBytes : Nat) (text : String) : String :=
  String.ofList (fitPrefix jsonWeight (cap - terminalBytes - 4) text.toList)

def diagnosticCharge (cap : Nat) (message : String) : Nat :=
  2 + ((fitPrefix jsonWeight (cap - 4) message.toList).map jsonWeight).sum

def executionTimeout (ms : Nat) (retained settlesOnRevoke : Bool) : String :=
  "execution timed out during execution (" ++ toString ms ++ "ms)" ++
    (if retained then "; retained variables were " ++ (if settlesOnRevoke then "preserved" else "cleared") else "")

inductive RunEvent | callback (label : String) | print (text : String) | deadline
structure Program where
  timedOut : Bool := false
  calls : List String := []
  printed : String := ""
  deriving DecidableEq

def advance (s : Program) (e : RunEvent) : Program :=
  if s.timedOut then s else
    match e with
    | .callback label => {s with calls := s.calls ++ [label]}
    | .print text => {s with printed := s.printed ++ text}
    | .deadline => {s with timedOut := true}

theorem deadline_seals_callbacks_and_text (s : Program) (events : List RunEvent) (closed : s.timedOut) :
    events.foldl advance s = s := by
  induction events with
  | nil => rfl
  | cons e es ih => simpa [advance, closed] using ih

structure Trace where
  text : String
  truncated : Bool
  calls : List String
  error : String
  fresh : String
  terminalBytes : Option Nat := none
  deriving FromJson

def checkRun (mode : String) (chargeFromInput : Option Nat) (t : Trace) : Option String := Id.run do
  if !["fits","overflow","deadline","tight-deadline"].contains mode then return some "mode"
  let timedOut := mode == "deadline" || mode == "tight-deadline"
  let cap := if mode == "deadline" then 256 else 64
  let emitted := if timedOut then "began\n" else if mode == "fits" then "hello\n"
                 else String.ofList (List.replicate 128 'x') ++ "\n"
  let schedule := [RunEvent.callback "before", .print emitted] ++
    (if timedOut then [.deadline] else []) ++ [.callback "after"]
  let program := schedule.foldl advance {}
  -- Older trace files omitted the diagnostic charge. They retain their
  -- previously observed prefix; new timeout traces supply the measured charge.
  if let some expected := chargeFromInput then
    if t.terminalBytes != some expected then return some "diagnostic charge"
  let prefixText := match timedOut, chargeFromInput.or t.terminalBytes with
    | true, none => if mode == "tight-deadline" then "" else emitted
    | _, charge => budgetedText cap (charge.getD 0) program.printed
  if t.truncated != (prefixText != emitted) then return some "truncation"
  if t.text != prefixText then return some "output"
  if t.calls != program.calls then return some "execution"
  if t.error != (if program.timedOut then "timeout" else "success") then return some "settlement"
  if t.fresh != "fresh\n" then return some "subsequent run"
  return none
def judge (mode : String) := checkRun mode none

structure RunInput where
  mode : String
  retained : Bool
  timeoutMs : Nat
  settlesOnRevoke : Bool
  deriving FromJson

def judgeConfigured (i : RunInput) (t : Trace) :=
  let timeout := i.mode == "deadline" || i.mode == "tight-deadline"
  let cap := if i.mode == "deadline" then 256 else 64
  let charge := if timeout then diagnosticCharge cap (executionTimeout i.timeoutMs i.retained i.settlesOnRevoke) else 0
  checkRun i.mode (some charge) t


inductive CallbackOp | enterOld | expire | enterFresh | releaseOld | releaseFresh
  deriving FromJson
/-- A blocked producer may resolve after expiry while a new call is waiting. -/
def callbackStages (ops : List CallbackOp) : List Json := Id.run do
  let mut old : Program := {}
  let mut fresh : Program := {}
  let mut rows := #[]
  for op in ops do
    match op with
    | .enterOld => old := advance old (.callback "old-enter")
    | .expire => old := advance old .deadline
    | .enterFresh => fresh := advance fresh (.callback "fresh-enter")
    | .releaseOld => old := advance (advance old (.print "old\n")) (.callback "old-after")
    | .releaseFresh => fresh := advance (advance fresh (.print "fresh\n")) (.callback "fresh-after")
    rows := rows.push <| Json.mkObj [("calls", toJson [old.calls, fresh.calls]),
      ("output", toJson [old.printed, fresh.printed])]
  return rows.toList

structure TextLedger where
  remaining : Nat
  entries : List String := []
  truncated : Bool := false

def offerText (s : TextLedger) (text : String) : TextLedger :=
  if s.truncated then s else
    let separator := if s.entries.isEmpty then 0 else 1
    let cost := 2 + (text.toList.map jsonWeight).sum + separator
    if cost ≤ s.remaining then
      ⟨s.remaining - cost,s.entries ++ [text],false⟩
    else
      let visible := String.ofList (fitPrefix jsonWeight (s.remaining - separator - 2) text.toList)
      ⟨0,s.entries ++ (if visible.isEmpty then [] else [visible]),true⟩

theorem sealed_ledger_ignores_further_prints (s : TextLedger) (entries : List String)
    (closed : s.truncated = true) : entries.foldl offerText s = s := by
  induction entries with
  | nil => rfl
  | cons e rest ih => simpa [offerText,closed] using ih

structure LedgerPlan where
  cap : Model.ByteCount
  entries : List String
  diagnostic : Option String
  deriving FromJson

def ledgerStages (i : LedgerPlan) : List Json := Id.run do
  let mut s : TextLedger := ⟨i.cap-2,[],false⟩
  let row := fun (xs : List String) (lost : Bool) => Json.mkObj [("entries",toJson xs),("truncated",toJson lost)]
  let mut rows := #[]
  for entry in i.entries do
    s := offerText s entry
    rows := rows.push (row s.entries s.truncated)
  let charge := i.diagnostic.map (diagnosticCharge i.cap) |>.getD 0
  let cropped := i.diagnostic.any fun msg => (msg.toList.map jsonWeight).sum + 2 > charge
  let terminal := s.entries.foldl offerText ⟨i.cap-2-charge,[],false⟩
  return (rows.push (row terminal.entries (s.truncated || cropped || terminal.truncated))).toList

def callbackDeadlineRefinement : Smh.Refinement
    (⟨{},advance⟩ : Smh.Machine Program RunEvent) Model.liveOutput where
  state s := (!s.timedOut,s.calls)
  event | .callback label => some (.write label) | .deadline => some .stop | .print _ => none
  init := rfl
  step s e := by cases h : s.timedOut <;> cases e <;> simp [advance,Model.liveOutput,h]

def sessionTrace (k : Model.CardOccurrence) : Smh.Refinement Model.observedSession
    Model.liveOutput :=
  Model.observeUnit (callbackDeadlineRefinement) fun
    | .stop j | .signal j .deadline => if j = k then some .deadline else none
    | .signal j (.callback x) => if j = k then some (.callback x) else none
    | _ => none

def callbackReservations (k : Model.CardOccurrence) (cap limit : Nat) : Smh.Refinement Model.observedSession
    (Model.reservationBook cap limit) :=
  Model.observeSession _ (Model.onSurface k fun
    | .reservation op => some op
    | _ => none)

def sessionDeadlines (k : Model.CardOccurrence) : Smh.Refinement
    (Model.inFlightProtocol k {} (fun e : Model.OutputOp => match e with
      | .write x => .callback x | .stop => .deadline))
    Model.liveOutput where
  state s := (s.val.surfaces k).callbacks
  event := some
  init := rfl
  step s e := by
    cases e <;> simp [Model.inFlightProtocol,s.property,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionDeadlinesMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks (Model.whenLive k (sessionDeadlines k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionDeadlinesDecoder (k : Model.CardOccurrence) : Model.LiveDecoderFor (sessionDeadlines k) where
  read
    | .signal j (.callback v) => if j = k then some (.write v) else none
    | .signal j .deadline => if j = k then some .stop else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionDeadlinesExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine
    (Model.liveExecution k (Model.surfaceSlice k) (sessionDeadlines k) (sessionDeadlinesDecoder k)) :=
  Model.liveExecutionProjection k (Model.surfaceSlice k) (sessionDeadlines k) (sessionDeadlinesMixed k) (sessionDeadlinesDecoder k)

theorem callbackDeadlineRefinementInHost :
    Model.HostSubstitution (callbackDeadlineRefinement) :=
  Model.substituteInHost _

theorem sessionDeadlinesInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionDeadlinesExecution k)) :=
  Model.replayInHost _

end Unit44
