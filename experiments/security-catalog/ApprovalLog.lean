import Approval
import Fork
import «ApprovalLogProgram.types»

namespace HarnessSecurity.ApprovalLog
open Lean Pure Fork

structure Ask where
  id : String
  tool : String
  callId : Option String
  reason : Option String

def askedData (a : Ask) := obj ([("id",toJson a.id),("toolName",toJson a.tool)] ++
  a.callId.toList.map (fun v => ("callId",toJson v)) ++ a.reason.toList.map (fun v => ("reason",toJson v)))

def decidedData (id outcome : String) := obj [("id",toJson id),("outcome",toJson outcome)]

def askedRow (a : Ask) (seq : Nat) (time : Json) := row auditAskTag seq time (askedData a)
def decidedRow (id result : String) (seq : Nat) (time : Json) := row auditDecisionTag seq time (decidedData id result)

def outcome (q : Approval.Question) := Approval.answer q.policy q.raw q.earlyAbort q.abortWon q.answerThrew

/-- The log belongs to the session object captured at entry. Other appends
to this object while decide is pending appear in middle. A false commit flag
means the corresponding append failed before commit. -/
def run (log middle : List Json) (a : Ask) (q : Approval.Question) (ta td : Json)
    (openTurn askOK decisionOK : Bool) : List Json × Option String :=
  if !(openTurn && askOK) then (log,none) else
  let prefixLog := log ++ [askedRow a log.length ta] ++ middle
  if decisionOK then (prefixLog ++ [decidedRow a.id (outcome q) prefixLog.length td],some (outcome q))
  else (prefixLog,none)

theorem return_iff (log middle : List Json) (a : Ask) (q : Approval.Question) (ta td : Json)
    (openTurn askOK decisionOK : Bool) (result : String) :
    (run log middle a q ta td openTurn askOK decisionOK).2 = some result ↔
      openTurn = true ∧ askOK = true ∧ decisionOK = true ∧ outcome q = result := by
  cases openTurn <;> cases askOK <;> cases decisionOK <;> simp [run]

private theorem at_append (before after : List Json) (e : Json) :
    (before ++ e :: after)[before.length]? = some e := by simp

theorem returned_positions (log middle : List Json) (a : Ask) (q : Approval.Question) (ta td : Json)
    (openTurn askOK decisionOK : Bool) (result : String)
    (returned : (run log middle a q ta td openTurn askOK decisionOK).2 = some result) :
    let rows := (run log middle a q ta td openTurn askOK decisionOK).1
    let endSeq := log.length + 1 + middle.length
    rows[log.length]? = some (askedRow a log.length ta) ∧
    rows[endSeq]? = some (decidedRow a.id result endSeq td) ∧ log.length < endSeq := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (return_iff ..).mp returned
  dsimp only
  let pre := log ++ [askedRow a log.length ta] ++ middle
  have len : pre.length = log.length + 1 + middle.length := by simp [pre]; omega
  constructor
  · simp [run,List.append_assoc]
  · constructor
    · change (pre ++ [decidedRow a.id (outcome q) pre.length td])[_]? = _
      rw [← len]
      exact at_append pre [] _
    · omega

/-- Recover questions from durable visible fields using the approval UUID.
This lookup neither inspects nor assumes uniqueness of the public tool call ID. -/
def questionsFor (id : String) (rows : List Json) :=
  rows.filter fun e => auditAsked (kind e) && txt (data e) "id" == id

private theorem own_question (a : Ask) (n : Nat) (t : Json) :
    auditAsked (kind (askedRow a n t)) && (txt (data (askedRow a n t)) "id" == a.id) := by
  cases a with
  | mk id tool callId reason =>
    cases callId <;> cases reason <;> change (true && (id == id)) = true <;> simp

theorem unique_question_on_return (log middle : List Json) (a : Ask) (q : Approval.Question) (ta td : Json)
    (openTurn askOK decisionOK : Bool) (result : String)
    (returned : (run log middle a q ta td openTurn askOK decisionOK).2 = some result)
    (before : questionsFor a.id log = []) (during : questionsFor a.id middle = []) :
    questionsFor a.id (run log middle a q ta td openTurn askOK decisionOK).1 =
      [askedRow a log.length ta] := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (return_iff ..).mp returned
  let p (e : Json) := auditAsked (kind e) && txt (data e) "id" == a.id
  have yes : p (askedRow a log.length ta) = true := own_question _ _ _
  have no (n : Nat) : p (decidedRow a.id (outcome q) n td) = false := rfl
  change log.filter p = [] at before
  change middle.filter p = [] at during
  change (((log ++ [askedRow a log.length ta]) ++ middle) ++ [_]).filter p = _
  simp [List.filter_append,yes,no,before,during]

theorem failed_decision_hides_answer (log middle : List Json) (a : Ask) (left right : Approval.Question)
    (ta td : Json) :
    run log middle a left ta td true true false = run log middle a right ta td true true false ∧
    (run log middle a left ta td true true false).2 = none := ⟨rfl,rfl⟩

structure Invocation where
  tool : String
  publicId : String
  reason : Option String

def nativeAsk (id : String) (c : Invocation) : Ask := ⟨id,c.tool,some c.publicId,c.reason⟩

def reachesService (q : Approval.Question) (st : Approval.Stages) :=
  st.ready && !st.cancelledOnEntry && !st.prepareThrew && q.service && q.agent

/-- Native ask path, including a missing/throwing service result and the
downstream guards, cancellation and registration checks of the staged slot. -/
def native (log middle : List Json) (id : String) (c : Invocation) (q : Approval.Question)
    (st : Approval.Stages) (ta td : Json) (turn askOK decisionOK : Bool) : List Json × Bool :=
  if reachesService q st then
    let r := run log middle (nativeAsk id c) q ta td turn askOK decisionOK
    (r.1,r.2 == some "allowed-once" && Approval.admitsBody "ask" q st)
  else (log,false)

theorem native_body_evidence (log middle : List Json) (id : String) (c : Invocation) (q : Approval.Question)
    (st : Approval.Stages) (ta td : Json) (turn askOK decisionOK : Bool)
    (entered : (native log middle id c q st ta td turn askOK decisionOK).2 = true) :
    let rows := (native log middle id c q st ta td turn askOK decisionOK).1
    let n := log.length+1+middle.length
    turn = true ∧ askOK = true ∧ decisionOK = true ∧
      rows[log.length]? = some (askedRow (nativeAsk id c) log.length ta) ∧
      rows[n]? = some (decidedRow id "allowed-once" n td) ∧ log.length < n := by
  cases reaches : reachesService q st <;> simp [native,reaches] at entered
  obtain ⟨returned,_⟩ := entered
  obtain ⟨h1,h2,h3,_⟩ := (return_iff ..).mp returned
  obtain ⟨a,b,lt⟩ := returned_positions _ _ _ _ _ _ _ _ _ _ returned
  exact ⟨h1,h2,h3,by simpa [native,reaches] using a,by simpa [native,reaches,nativeAsk] using b,lt⟩

inductive Mark | start | finish | ask (id : String) | decision (id : String) | other
  deriving DecidableEq

def mark (e : Json) :=
  if auditStart (kind e) then Mark.start else if auditEnd (kind e) then .finish else
  if auditAsked (kind e) then .ask (txt (data e) "id") else
  if auditDecided (kind e) then .decision (txt (data e) "id") else .other

structure Pending where
  active : Bool := false
  ids : List String := []

def step (s : Pending) : Mark → Pending
  | .start => ⟨true,[]⟩
  | .finish => {}
  | .ask id => if s.active && !s.ids.contains id then {s with ids := s.ids ++ [id]} else s
  | .decision id => {s with ids := s.ids.filter (· != id)}
  | .other => s

def pending (events : List Json) := (events.map mark).foldl step {}

/-- Read the most recent turn marker and the most recent approval/turn marker
relevant to this ID directly from the input, independently of the pending set. -/
def turnMarker : Mark → Option Bool | .start => some true | .finish => some false | _ => none

def approvalMarker (id : String) : Mark → Option Bool
  | .start | .finish => some false
  | .ask x => if x = id then some true else none
  | .decision x => if x = id then some false else none
  | .other => none

def newest (f : Mark → Option Bool) (xs : List Mark) := (xs.reverse.findSome? f).getD false

private theorem scan (xs : List Mark) (id : String) :
    let s := xs.foldl step {}
    s.ids.Nodup ∧ s.active = newest turnMarker xs ∧
      (id ∈ s.ids ↔ newest turnMarker xs = true ∧ newest (approvalMarker id) xs = true) := by
  induction xs using List.reverseRecOn with
  | nil => simp [newest]
  | append_singleton xs m ih =>
    obtain ⟨nd,active,mem⟩ := ih
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    cases m with
    | start | finish | other => simp_all [step,newest,List.findSome?,turnMarker,approvalMarker]
    | ask x =>
      by_cases eq : x = id
      · subst x
        cases live : (xs.foldl step {}).active <;> by_cases hit : id ∈ (xs.foldl step {}).ids <;>
          simp_all [step,newest,List.findSome?,turnMarker,approvalMarker,List.nodup_append]; grind
      · cases live : (xs.foldl step {}).active <;> by_cases hit : x ∈ (xs.foldl step {}).ids <;>
          simp_all [step,newest,List.findSome?,turnMarker,approvalMarker,List.nodup_append,Ne.symm eq]; grind
    | decision x =>
      have filtered := nd.filter (fun y => y != x)
      by_cases eq : x = id <;> simp_all [step,newest,List.findSome?,turnMarker,approvalMarker,Ne.symm]

theorem pending_exactly (events : List Json) (id : String) :
    id ∈ (pending events).ids ↔ newest turnMarker (events.map mark) = true ∧
      newest (approvalMarker id) (events.map mark) = true := (scan (events.map mark) id).2.2

theorem pending_unique (events : List Json) : (pending events).ids.Nodup := (scan (events.map mark) "").1

/-- Recovery tracks UUID values, not distinct occurrences of an ID. -/
theorem reused_id_one_decision (id : String) (s : Pending) :
    (([Mark.start,.ask id,.ask id,.decision id]).foldl step s).ids = [] := by simp [step]

def cancelRows (events : List Json) (seq : Nat) (time : Json) :=
  (pending events).ids.zipIdx.map fun (id,i) => decidedRow id auditCancelled (seq+i) time

theorem cancellation_at (events : List Json) (seq i : Nat) (time : Json) :
    (cancelRows events seq time)[i]? =
      ((pending events).ids[i]?).map (fun id => decidedRow id "cancelled" (seq+i) time) := by
  simp [cancelRows,List.getElem?_zipIdx,Option.map_map,auditCancelled,Function.comp_def]

end HarnessSecurity.ApprovalLog
