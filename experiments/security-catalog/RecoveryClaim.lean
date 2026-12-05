import RecoveryKeys

namespace HarnessSecurity.RecoveryClaim
open Lean Fork RecoveryKeys

/-- Public recovery fields read from the serialized tool result. -/
structure Claim where
  id : String
  code : String
  content : Json
  references : Json
deriving BEq

def readClaim (e : Json) : Claim :=
  let msg := val (data e) "message"
  ⟨txt msg "toolCallId", txt (val (data e) "error") "code", val msg "content", val e "sourceEventSeqs"⟩

def expected (key : String) (started : Option Nat) : Claim :=
  let (code, message) := match started with
    | some _ => ("TOOL_OUTCOME_UNKNOWN", Pure.resumeStartedText)
    | none => ("TOOL_NOT_STARTED", Pure.resumeNotStartedText)
  ⟨key, code, toJson [obj [("type",toJson "text"), ("text",toJson message)]],
    match started with | none => .null | some n => toJson [n]⟩

def claims (key : String) (events output : List Json) :=
  ((output.take (events.foldl observe {}).calls.length).map readClaim).filter (fun c => c.id == key)

theorem serialized_claim (c : Call) (n : Nat) (time : Json) :
    readClaim (recoveryResult true c n time) = expected c.id c.started := by
  cases c with | mk id t s start => cases start <;> rfl

theorem claims_from_file (events output : List Json) (turn : Nat) (last : Json) (key : String)
    (opened : (events.foldl observe {}).turn = some turn) (ending : events.getLast? = some last)
    (done : ColdRestore.repair events = some output) :
    claims key events output = (events.foldl (advance key) none).toList.map (fun c => expected c.id c.started) := by
  unfold claims
  rw [repair_tool_prefix events output turn last opened ending done, ← single_id_replay]
  generalize (events.foldl observe {}).calls = calls
  have fields : (calls.zipIdx.map (fun (c,i) => recoveryResult true c (seq last + 1 + i) (val last "time"))).map readClaim =
      calls.map (fun c => expected c.id c.started) := by
    conv_rhs => rw [← List.zipIdx_map_fst (l := calls) (i := 0), List.map_map]
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact serialized_claim _ _ _
  rw [fields]
  clear fields
  induction calls with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.id = key <;> cases hs : c.started <;> simp_all [select,expected]

/-- On a log whose sequence numbers equal file positions, an unknown-outcome
    reference identifies an actual start row for the reported public ID. -/
theorem unknown_points_to_file_row (events output : List Json) (turn : Nat) (last : Json) (key : String)
    (opened : (events.foldl observe {}).turn = some turn) (ending : events.getLast? = some last)
    (done : ColdRestore.repair events = some output)
    (numbered : ∀ i row, events[i]? = some row → seq row = i)
    (claim : Claim) (reported : claim ∈ claims key events output) (unknown : claim.code = "TOOL_OUTCOME_UNKNOWN") :
    ∃ (i : Nat) (row : Json), claim.references = toJson [i] ∧ events[i]? = some row ∧ kind row = "tool/call" ∧
      txt (data row) "callId" = claim.id := by
  rw [claims_from_file _ _ _ _ _ opened ending done, ← single_id_replay] at reported
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp reported
  have pending := List.mem_of_mem_filter hc
  cases hs : c.started with
  | none => simp [hs,expected] at unknown
  | some n =>
    obtain ⟨row,member,tag,id,hn⟩ := recovered_start_has_log_evidence _ _ _ pending hs
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp member
    have eq : n = i := hn.symm.trans (numbered i row hi)
    exact ⟨i,row,by simp [expected,eq],hi,tag,id⟩

def advertises (key : String) (e : Json) :=
  (arr (val (val (data e) "message") "content")).any (fun b => Pure.rkToolBlock (kind b) && txt b "id" == key)

def matchingStart (key : String) (e : Json) : Option Nat :=
  if kind e = "tool/call" ∧ txt (data e) "callId" = key then some (seq e) else none

/-- Rows between this advertisement and the next reset, replacement, or
    matching append-result. Starts of the same or other calls are allowed. -/
def sameLifetime (key : String) (turn step : Nat) (e : Json) : Bool :=
  match kind e with
  | "turn/start" | "turn/end" | "step/end" => false
  | "assistant/message" => !advertises key e
  | "tool/result" => !Pure.forkEndsCall (op e) (key == txt (val (val (data e) "message") "source") "callId")
      turn step (nat (data e) "turn") (nat (data e) "step")
  | _ => true

private theorem lifetime_step (key : String) (turn step : Nat) (start : Option Nat) (e : Json)
    (kept : sameLifetime key turn step e) :
    advance key (some ⟨key,turn,step,start⟩) e =
      some ⟨key,turn,step,matchingStart key e <|> start⟩ := by
  unfold sameLifetime at kept
  unfold advance matchingStart
  generalize h : kind e = tag at *
  split at kept <;> simp_all [advertises, Option.filter]
  all_goals split <;> simp_all
  by_cases eq : txt (data e) "callId" = key <;> simp [eq]

/-- Only the most recent matching tool/call since this advertisement can
    determine its code, retry guidance and source reference. -/
theorem latest_advertised_lifetime (prior tail output : List Json) (ad last : Json) (turn : Nat) (key : String)
    (tag : kind ad = "assistant/message") (containsCall : advertises key ad)
    (alive : ∀ e ∈ tail, sameLifetime key (nat (data ad) "turn") (nat (data ad) "step") e)
    (opened : ((prior ++ [ad] ++ tail).foldl observe {}).turn = some turn)
    (ending : (prior ++ [ad] ++ tail).getLast? = some last)
    (done : ColdRestore.repair (prior ++ [ad] ++ tail) = some output) :
    claims key (prior ++ [ad] ++ tail) output = [expected key (tail.filterMap (matchingStart key)).getLast?] := by
  rw [claims_from_file _ _ _ _ _ opened ending done]
  have replay : (prior ++ [ad] ++ tail).foldl (advance key) none =
      some ⟨key,nat (data ad) "turn",nat (data ad) "step",(tail.filterMap (matchingStart key)).getLast?⟩ := by
    clear opened ending done
    induction tail using List.reverseRecOn with
    | nil =>
      unfold advertises at containsCall
      simp [List.foldl_append,advance,tag,containsCall]
    | append_singleton xs e ih =>
      have hx := ih (fun r hr => alive r (List.mem_append_left _ hr))
      rw [← List.append_assoc,List.foldl_append, List.foldl_cons,List.foldl_nil,hx,
        lifetime_step _ _ _ _ _ (alive e (by simp))]
      cases h : matchingStart key e <;> simp [h]
  rw [replay]
  rfl

end HarnessSecurity.RecoveryClaim
