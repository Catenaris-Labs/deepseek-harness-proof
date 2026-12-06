import PiContextSecrecy
import PiSummaryText
import «PiSummaryProgram.types»

namespace HarnessSecurity.PiSummaryRequest
open Lean Fork PiContextProjection PiContextSecrecy
open PiSummaryText

inductive Phase | history | turn deriving BEq, DecidableEq, Repr

/-- JS enumeration and stringification are sampled per public tool-call
    occurrence, preserving insertion order even for equal JSON objects. -/
abbrev Arguments := Phase → Nat → Nat → Json → List (String × String)

private def headUnits : Nat → List Char → List Char
  | _, [] => []
  | n, c::cs =>
    let width := if c.toNat > 65535 then 2 else 1
    if width <= n then c :: headUnits (n-width) cs else []

def truncate (s : String) :=
  let n := units s
  let cap := Pure.srCap.toNat
  if Pure.srShort n cap then s else PiSummaryText.truncated (String.ofList (headUnits cap s.toList)) (n-cap)

private def contentText (c : Json) (separator : String) :=
  c.getStr?.toOption.getD (String.intercalate separator
    (((arr c).filter (fun b => kind b == "text")).map (txt · "text")))

private def nonempty (s : String) (frame : String → String) := if s.isEmpty then [] else [frame s]

def linesFor (args : Arguments) (phase : Phase) (i : Nat) (m : Json) : List String := Id.run do
  let c := val m "content"
  match role m with
  | "user" => return nonempty (contentText c "") PiSummaryText.userLine
  | "toolResult" => return nonempty (contentText c "") (fun s => PiSummaryText.resultLine (truncate s))
  | "assistant" =>
    let blocks := arr c
    let calls := blocks.zipIdx.filterMap fun (b,j) =>
      if kind b != "toolCall" then none else
        let bindings := (args phase i j (val b "arguments")).map fun (k,v) => PiSummaryText.arg k v
        some (PiSummaryText.call (txt b "name") (String.intercalate ", " bindings))
    let text := if blocks.any (fun b => kind b == "text") then [PiSummaryText.assistantLine (contentText c "\n")] else []
    return text ++ (if calls.isEmpty then [] else [PiSummaryText.callLine (String.intercalate "; " calls)])
  | _ => return []

def serialize (args : Arguments) (phase : Phase) (ms : List Json) :=
  String.intercalate "\n\n" (ms.zipIdx.flatMap fun (m,i) => linesFor args phase i m)

def prompt (args : Arguments) (extra : String) (b : SummaryBatch) : Phase → String
  | .history =>
    let prior := b.previous.getD ""
    let base := if prior.isEmpty then PiSummaryText.initial else PiSummaryText.update
    PiSummaryText.conversation (serialize args .history b.history) ++ (if prior.isEmpty then "" else PiSummaryText.previous prior) ++
      (if extra.isEmpty then base else PiSummaryText.focus base extra)
  | .turn =>
    let base := PiSummaryText.turn (serialize args .turn b.turn)
    if extra.isEmpty then base else PiSummaryText.turnFocus base extra

def phases (b : SummaryBatch) : List Phase :=
  if Pure.srSplit b.split b.turnCount then
    (if Pure.srHistory b.historyCount then [.history] else []) ++ [.turn]
  else [.history]

structure Caller where
  model : Json
  apiKey : Option Json := none
  headers : Option Json := none
  env : Option Json := none
  thinking : Option String := none
  sessionId : Option String := none
  signal : Option Json := none

structure Request where
  model : Json
  context : Json
  options : Json
  deriving BEq

private def field (k : String) (v : Option Json) := v.toList.map (fun x => (k,x))

def request (args : Arguments) (extra : String) (clock : Nat) (freshId : String)
    (b : SummaryBatch) (c : Caller) (p : Phase) : Request :=
  let system := obj [("role",toJson "system"),("content",toJson PiSummaryText.systemPrompt),("timestamp",toJson 0)]
  let text := obj [("type",toJson "text"),("text",toJson (prompt args extra b p))]
  let user := obj [("role",toJson "user"),("content",toJson [text]),("timestamp",toJson clock)]
  let reasoning := if (val c.model "reasoning").getBool?.toOption.getD false then
      c.thinking.filter (fun s => s != "" && s != "off") else none
  let options := obj (field "signal" c.signal ++ field "apiKey" c.apiKey ++ field "headers" c.headers ++
    field "env" c.env ++ field "reasoning" (reasoning.map toJson) ++
    [("cacheRetention",toJson PiSummaryText.cache),("sessionId",toJson (c.sessionId.getD freshId))])
  ⟨c.model,obj [("messages",toJson [system,user])],options⟩

inductive Delay | proceed | abort | failed deriving BEq, Repr
inductive Reply
  | failed
  | returned (stop : String) (toolCall transient : Bool) (delay : Delay)
  deriving BEq, Repr

def replyOf (m : Json) (transient : Bool) (delay : Delay) : Reply :=
  .returned (txt m "stopReason") ((arr (val m "content")).any (fun b => Pure.srCall (kind b))) transient delay

structure Outcome where
  calls : Nat
  accepted : Bool
  deriving BEq

/-- A thrown producer or callback ends this attempt. Abort during the
    backoff sleep returns an aborted copy of the error response with its
    original content. The summary validator still checks its tool calls. -/
def attempt (results : Nat → Reply) (i : Nat) (remaining : Nat) : Outcome :=
  match results i with
  | .failed => ⟨1,false⟩
  | .returned stop tool transient delay =>
    if stop != "error" then ⟨1,!Pure.piSummaryRejectStop stop && !tool⟩ else
      if Pure.srEndRetry 0 remaining transient then ⟨1,false⟩ else
        match delay with
        | .failed => ⟨1,false⟩
        | .abort => ⟨1,!tool⟩
        | .proceed => match remaining with
          | 0 => ⟨1,false⟩
          | n+1 => let next := attempt results (i+1) n
                   ⟨next.calls+1,next.accepted⟩

structure Send where
  phase : Phase
  payload : Request
  deriving BEq

/-- The completion boundary may be the supplied stream function or the
    stock completion function. Retries reuse the same request and routing id. -/
def dispatch (make : Nat → Phase → Request) (response : Phase → Request → Nat → Reply) (budget : Nat) :
    Nat → List Phase → List Send
  | _, [] => []
  | index, p::ps =>
    let req := make index p
    let done := attempt (response p req) 0 budget
    List.replicate done.calls ⟨p,req⟩ ++ (if done.accepted then dispatch make response budget (index+1) ps else [])

def sends (millis : String → Json) (cost : Json → Nat) (args : Arguments) (extra : String)
    (clock : Nat → Nat) (freshId : Nat → String) (c : Caller)
    (response : Phase → Request → Nat → Reply) (keep retries : Nat) (path : List Json) : List Send :=
  match batchFromPath millis cost path keep with
  | none => []
  | some b => dispatch (fun i => request args extra (clock i) (freshId i) b c) response retries 0 (phases b)

theorem selected_requests_private (millis : String → Json) (cost : Json → Nat) (args : Arguments) (extra : String)
    (clock : Nat → Nat) (freshId : Nat → String) (c : Caller) (response : Phase → Request → Nat → Reply)
    (keep retries : Nat) (a b : List Json) (h : List.Forall₂ StoredPair a b) :
    sends millis cost args extra clock freshId c response keep retries a =
      sends millis cost args extra clock freshId c response keep retries b := by
  simp only [sends,selected_batch_private millis cost _ _ h]

theorem split_with_only_hidden_history (args : Arguments) (b : SummaryBatch) (split : b.split = true)
    (turn : 0 < b.turnCount) (history : 0 < b.historyCount) (empty : b.history = []) :
    phases b = [.history,.turn] ∧ serialize args .history b.history = "" := by
  simp [phases,split,Pure.srSplit,Pure.srHistory,turn,history,empty,serialize]

theorem no_prefix_after_rejection (make : Nat → Phase → Request) (response : Phase → Request → Nat → Reply)
    (budget : Nat) (tail : List Phase) (reject : (attempt (response .history (make 0 .history)) 0 budget).accepted = false) :
    dispatch make response budget 0 (.history :: tail) =
      List.replicate (attempt (response .history (make 0 .history)) 0 budget).calls ⟨.history,make 0 .history⟩ := by
  simp [dispatch,reject]

/-- The stock generator refuses an incomplete history before asking for the
    turn prefix, even when retry budget remains. -/
theorem length_stops_split (make : Nat → Phase → Request) (response : Phase → Request → Nat → Reply)
    (budget : Nat) (tool transient : Bool) (delay : Delay)
    (shortened : response .history (make 0 .history) 0 = .returned "length" tool transient delay) :
    dispatch make response budget 0 [.history,.turn] = [⟨.history,make 0 .history⟩] := by
  cases budget <;> simp [dispatch,attempt,shortened,Pure.piSummaryRejectStop]

theorem attempts_bounded (results : Nat → Reply) (i remaining : Nat) :
    0 < (attempt results i remaining).calls ∧ (attempt results i remaining).calls <= remaining+1 := by
  induction remaining generalizing i with
  | zero =>
    cases h : results i with
    | failed => simp [attempt,h]
    | returned stop tool transient d =>
      by_cases hs : stop = "error" <;> simp [attempt,h,hs,Pure.srEndRetry]
  | succ n ih =>
    cases h : results i with
    | failed => simp [attempt,h]
    | returned stop tool transient d =>
      have positive : ¬ ((n : Int) + 1 ≤ 0) := by omega
      have bound := (ih (i+1)).2
      by_cases hs : stop = "error" <;> cases transient <;> cases d
      all_goals rw [attempt]
      all_goals simp [h,hs,Pure.srEndRetry,positive]
      all_goals omega

end HarnessSecurity.PiSummaryRequest
