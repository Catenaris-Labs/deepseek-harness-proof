import PiErrorDisplay
import «PiConnectionProgram.types»

namespace HarnessSecurity.PiConnectionDisplay
open PiErrorDisplay Pure

/-- Projection of one JavaScript cause. rendered is String(value). code is
    String(code) only for strings and numbers. The host supplies these primitive
    observations, including for a non-Error object at the end of an Error chain. -/
structure Node where
  object : Bool
  isError : Bool
  name : String
  message : String
  code : Option String
  rendered : String

private def looksTimedOut (s : String) : Bool :=
  let lower := String.ofList (s.toList.map Char.toLower)
  ["timeout", "timedout", "time out", "timed out"].any (fun token => lower.contains token)

def wrapper (root : Node) (tail : List Node) : String :=
  let immediate := tail.head?
  if root.name == "AbortError" || root.message.contains "FetchRequestCanceledException" ||
      looksTimedOut (root.rendered ++ (immediate.map Node.rendered).getD "") then
    if immediate.any (fun n => n.object && n.code == some "UND_ERR_HEADERS_TIMEOUT") then
      piConnectionHeadersTimeout else piConnectionTimeout
  else if (((root :: tail).take piConnectionScanDepth.toNat).takeWhile Node.object).any
      (fun n => n.code == some "UND_ERR_INVALID_ARG" && n.message.contains "invalid onRequestStart method")
    then piConnectionMismatch else piConnectionDefault

def nodeDetail (n : Node) : String :=
  let detail := JsText.trim (if n.message.isEmpty then n.name else n.message)
  match n.code with
  | some code => piConnectionCode detail code (detail.contains code)
  | none => detail

def causeMessage (outer : String) (chain : List Node) : String :=
  match (((chain.take piConnectionCauseDepth.toNat).takeWhile Node.isError).getLast?) with
  | none => outer
  | some n =>
    let detail := nodeDetail n
    piConnectionJoin outer detail (outer.contains detail)

/-- Terminal ordinary fetch exception on Pi's key-authenticated OpenAI
    Responses path. cancelled is the signal at retryProviderRequest's catch;
    aborted is the later signal at the adapter catch. -/
def displayFailure (root : Node) (tail : List Node) (cancelled aborted : Bool) : Display :=
  let message := if cancelled then piConnectionCancelled else causeMessage (wrapper root tail) (root :: tail)
  ⟨piErrReason aborted, hinted (units message)⟩

theorem cancelled_erases_transport (a b : Node) (xs ys : List Node) (aborted : Bool) :
    displayFailure a xs true aborted = displayFailure b ys true aborted := rfl

theorem cause_depth (outer : String) (xs : List Node) :
    causeMessage outer xs = causeMessage outer (xs.take 5) := by
  simp [causeMessage,piConnectionCauseDepth,List.take_take]

/-- Even the SDK's longer dispatcher diagnostic scan cannot observe a ninth
    cause. The outer message and final emitted text both respect this bound. -/
theorem bounded_display (root : Node) (tail : List Node) (cancelled aborted : Bool) :
    displayFailure root tail cancelled aborted = displayFailure root (tail.take 7) cancelled aborted := by
  cases tail <;> simp [displayFailure,wrapper,causeMessage,piConnectionCauseDepth,
    piConnectionScanDepth,List.take_take]

theorem same_visible_chain (root : Node) (xs ys : List Node)
    (same : xs.take 7 = ys.take 7) (cancelled aborted : Bool) :
    displayFailure root xs cancelled aborted = displayFailure root ys cancelled aborted := by
  exact (bounded_display ..).trans ((congrArg (fun t => displayFailure root t cancelled aborted) same).trans
    (bounded_display ..).symm)

theorem final_reason (root : Node) (xs : List Node) (cancelled aborted : Bool) :
    (displayFailure root xs cancelled aborted).reason = if aborted then "aborted" else "error" := rfl

/-- The last row requested by the ordinary session handler, interpreted with
    the payload of its message occurrence; conditional on reaching transport. -/
def lastStored (auth : PiAuthHeaders.Input) (s : PiSessionAudit.State) (id : Nat)
    (payload : Nat → Option Display) : Option Display := do
  let _ ← PiAuthHeaders.wire auth
  let row ← (deliveredRows s id).getLast?
  payload row.token

theorem stored_failure (auth : PiAuthHeaders.Input) (s : PiSessionAudit.State) (id : Nat)
    (header : Option String) (sent : PiAuthHeaders.wire auth = some header)
    (root : Node) (tail : List Node) (cancelled aborted : Bool)
    (payload : Nat → Option Display) (forwarded : payload id = some (displayFailure root tail cancelled aborted)) :
    lastStored auth s id payload = some (displayFailure root (tail.take 7) cancelled aborted) := by
  rw [← bounded_display root tail cancelled aborted]
  simp only [lastStored,sent,journal_rows]
  cases s.flushed <;> simpa using forwarded

/-- Two calls may have different keys, session histories, occurrence IDs,
    and deeper transport causes. Their last stored reason and error text
    agree if the SDK-visible failure and cancellation decisions agree. -/
theorem stored_substitution (a b : PiAuthHeaders.Input) (sa sb : PiSessionAudit.State)
    (ia ib : Nat) (ha hb : Option String) (sentA : PiAuthHeaders.wire a = some ha)
    (sentB : PiAuthHeaders.wire b = some hb) (root : Node) (xs ys : List Node)
    (same : xs.take 7 = ys.take 7) (cancelled aborted : Bool)
    (pa pb : Nat → Option Display)
    (left : pa ia = some (displayFailure root xs cancelled aborted))
    (right : pb ib = some (displayFailure root ys cancelled aborted)) :
    lastStored a sa ia pa = lastStored b sb ib pb := by
  rw [stored_failure _ _ _ _ sentA _ _ _ _ _ left,
      stored_failure _ _ _ _ sentB _ _ _ _ _ right, same]

end HarnessSecurity.PiConnectionDisplay
