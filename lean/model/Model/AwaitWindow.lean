import Model.Session


namespace Model.AwaitWindow

/-! Live interleavings inside one logical Host operation.

The shared model treats `claim` and `recordUser` as separate events, and
`submit` as one event. The Host runs other requests while those operations are
suspended at an `await`. This file replays the schedules of
`evidence/shared/await-interleavings.e2e.ts`: the target prompt is paused either
between its claim splice and its `user/message` (five await points in
`agent.ts`), or inside prompt admission, while other requests complete. -/

/-- Requests completed while the paused operation waits. `steer` submits a
    second prompt in steer mode, `retry` resubmits the target request ID, and
    `moveTarget`/`moveOther` ask the queue to turn that item into steering. -/
inductive PausedRequest | stop | submit | steer | retry | moveTarget | moveOther
  deriving Lean.FromJson, DecidableEq

/-- Where the other requests land relative to the target's claim and admission.
    `window` is the real Host schedule; `before` and `after` are the two atomic
    orders it has to equal. -/
inductive Pos | before | window | after
  deriving DecidableEq

inductive TurnEnd | completed | aborted
  deriving DecidableEq

def target : PromptIdentity := ⟨⟨"target"⟩,⟨"target"⟩⟩
/-- A resubmission keeps the request ID; admission would allocate a new message ID. -/
def retried : PromptIdentity := ⟨⟨"target"⟩,⟨"target-retry"⟩⟩
def other : PromptIdentity := ⟨⟨"other"⟩,⟨"other"⟩⟩

structure LiveAgent where
  s : SessionState := {}
  users : List PromptIdentity := []
  ends : List TurnEnd := []
  results : List String := []
  running : Bool := false
  aborted : Bool := false
  /-- A waking input sent after cancellation is latched and replayed when the aborted turn ends. -/
  wake : Bool := false

def accepted (s : SessionState) (p : PromptIdentity) :=
  s.prompts.any (fun r => r.identity.requestId == p.requestId)

def claimed (s : SessionState) :=
  let rows := s.prompts.filter (fun r => r.place == .claimed)
  (rows.filter (·.atStep)).map PromptRow.identity ++ (rows.filter (!·.atStep)).map PromptRow.identity

/-- `agent.ts` appends one `user/message` per claimed input, step lane first. -/
def record (l : LiveAgent) : LiveAgent :=
  (claimed l.s).foldl (fun l p => {l with s := sessionStep l.s (.recordUser p), users := l.users ++ [p]}) l

def stepClaim (atTurn : Bool) (l : LiveAgent) : LiveAgent := record {l with s := sessionStep l.s (.claim atTurn)}

def hasQueued (l : LiveAgent) (atStep : Bool) := !(queuedAt l.s.prompts atStep).isEmpty

/-- Later steps of a completed turn claim the step lane until it is empty. -/
def finishTurn : Nat → LiveAgent → LiveAgent
  | 0, l => {l with ends := l.ends ++ [.completed], running := false}
  | n + 1, l => if hasQueued l true then finishTurn n (stepClaim false l)
      else {l with ends := l.ends ++ [.completed], running := false}

/-- A completed turn, or a latched wake, starts one turn per pending turn-lane input. -/
def drain : Nat → LiveAgent → LiveAgent
  | 0, l => l
  | n + 1, l => if hasQueued l false || hasQueued l true
      then drain n (finishTurn n (stepClaim true {l with running := true})) else l

/-- Cancellation of the running turn. The Host drops claimed input; the
    candidate repair returns it to the front of its lane, like crash repair. -/
def abortTurn (restore : Bool) (l : LiveAgent) : LiveAgent :=
  let rows := l.s.prompts
  let back := rows.filter (fun r => r.place == .claimed)
  let rest := rows.filter (fun r => r.place != .claimed)
  let prompts := if restore then back.map (fun r => {r with place := .queued}) ++ rest
    else rows.map (fun r => if r.place == .claimed then {r with place := .lost} else r)
  {l with s := {l.s with prompts}, ends := l.ends ++ [.aborted], running := false}

def submitLive (p : PromptIdentity) (steer : Bool) (l : LiveAgent) : LiveAgent :=
  let l := {l with results := l.results ++ ["ok"]}
  if accepted l.s p then l
  else if l.aborted then {l with s := sessionStep l.s (.submit p false), wake := true}
  else {l with s := sessionStep l.s (.submit p (steer && l.running))}

/-- Queue steering finds only a pending turn-lane item; a claimed item is gone. -/
def move (p : PromptIdentity) (l : LiveAgent) : LiveAgent :=
  if (queuedAt l.s.prompts false).contains p then
    {l with s := sessionStep (sessionStep l.s (.steer p.messageId .removeCanceled)) (.steer p.messageId .insertNextStep),
            results := l.results ++ ["ok"]}
  else {l with results := l.results ++ ["session/queue-item-not-found"]}

def apply (l : LiveAgent) : PausedRequest → LiveAgent
  | .stop => {l with results := l.results ++ ["ok"], aborted := l.aborted || l.running}
  | .submit => submitLive other false l
  | .steer => submitLive other true l
  | .retry => submitLive retried false l
  | .moveTarget => move target l
  | .moveOther => move other l

def fuel := 8

/-- One schedule of the claim window. The target is accepted on an idle agent,
    whose turn starts immediately. -/
def runWindow (restore : Bool) (pos : Pos) (ops : List PausedRequest) : LiveAgent := Id.run do
  let mut l : LiveAgent := {s := sessionStep {} (.submit target false), results := ["ok"], running := true}
  if pos != .before then l := {l with s := sessionStep l.s (.claim true)}
  if pos == .after then l := record l
  l := ops.foldl apply l
  if l.aborted then
    l := if pos == .window then abortTurn restore l else {l with ends := l.ends ++ [.aborted], running := false}
    if l.wake then l := drain fuel l
  else
    if pos == .before then l := stepClaim true l
    if pos == .window then l := record l
    l := drain fuel (finishTurn fuel l)
  return l

/-- Admission is suspended before its duplicate check. Requests completed
    meanwhile run on the idle agent, then the target is checked and queued. -/
def runAdmission (ops : List PausedRequest) : LiveAgent :=
  let l := ops.foldl (fun l op => drain fuel (apply l op)) {results := []}
  let l := drain fuel (submitLive target false l)
  {l with results := l.results.getLast?.toList ++ l.results.dropLast}

structure Observation where
  results : List String
  nextTurn : List String
  nextStep : List String
  users : List String
  ends : List String
  retry : String
  requeued : Bool
  deriving Lean.ToJson, DecidableEq

def display (p : PromptIdentity) := if p.requestId == target.requestId then "AWAIT_TARGET" else "AWAIT_OTHER"

def endText : TurnEnd → String
  | .completed => "completed"
  | .aborted => "aborted"

/-- Settled queues, admitted user messages and turn endings, then one retry of the target request. -/
def observe (l : LiveAgent) : Observation :=
  let retried := sessionStep l.s (.submit retried false)
  { results := l.results, nextTurn := (queuedAt l.s.prompts false).map display,
    nextStep := (queuedAt l.s.prompts true).map display, users := l.users.map display,
    ends := l.ends.map endText, retry := "ok", requeued := retried.prompts != l.s.prompts }

structure Schedule where
  point : String
  ops : List PausedRequest
  deriving Lean.FromJson

def replay (restore : Bool) (input : Schedule) : Lean.Json :=
  Lean.toJson (observe (if input.point == "admission" then runAdmission input.ops
    else runWindow restore .window input.ops))

/-- The window schedules exercised on the real Host at each of its five await points. -/
def windowSchedules : List (List PausedRequest) :=
  [[], [.stop], [.submit], [.steer], [.retry], [.moveTarget], [.submit, .moveOther],
   [.submit, .stop], [.stop, .submit], [.retry, .stop], [.steer, .stop]]

/-- A window schedule is linearizable when it settles like one of the atomic orders. -/
def linearizable (restore : Bool) (ops : List PausedRequest) :=
  observe (runWindow restore .window ops) = observe (runWindow restore .before ops) ∨
  observe (runWindow restore .window ops) = observe (runWindow restore .after ops)

instance (restore : Bool) (ops : List PausedRequest) : Decidable (linearizable restore ops) := by
  unfold linearizable; infer_instance

end Model.AwaitWindow
