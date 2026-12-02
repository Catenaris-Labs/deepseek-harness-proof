import Proofs
import PiReplayData
import PiReplayControl
import «PiReplayProgram.types»

namespace HarnessSecurity.PiReplay
open Pure

structure Model where
  provider : String
  api : String
  id : String
  deriving DecidableEq, Repr

structure Call where
  id : String
  name : String
  deriving DecidableEq, Repr

/-- src identifies a source message occurrence and survives copies. Only
tool-accounting fields are observed for source messages. -/
inductive Msg
  | assistant (src : Nat) (model : Model) (stop : String) (calls : List Call)
  | result (src : Nat) (id name : String)
  | system (src : Nat)
  | user (src : Nat)
  deriving DecidableEq, Repr

abbrev IdMap := String → Option String
abbrev Normalizer := Nat → Nat → String → String

def rewriteCalls (adapt : String → Nat → String) (map : IdMap) (i : Nat) :
    List Call → List Call × IdMap
  | [] => ([],map)
  | c :: cs =>
    let id := adapt c.id i
    let next := if id = c.id then map else fun k => if k = c.id then some id else map k
    let (tail,last) := rewriteCalls adapt next (i+1) cs
    ({c with id := id} :: tail,last)

def normalize (dest : Model) (adapt : Option Normalizer) (map : IdMap) : List Msg → List Msg
  | [] => []
  | m :: ms => match m with
    | .assistant n src stop cs =>
      if replaySame src.provider src.api src.id dest.provider dest.api dest.id then
        m :: normalize dest adapt map ms
      else match adapt with
      | none => m :: normalize dest none map ms
      | some f =>
        let (calls,next) := rewriteCalls (fun id i => f n i id) map 0 cs
        .assistant n src stop calls :: normalize dest adapt next ms
    | .result n id name =>
      let mapped := (map id).getD ""
      .result n (if replayMapResult mapped id then mapped else id) name :: normalize dest adapt map ms
    | _ => m :: normalize dest adapt map ms

inductive Out | original (msg : Msg) | synthetic (c : Call) deriving DecidableEq, Repr

structure State where
  pending : List Call := []
  seen : List String := []
  held : List Nat := []

def missing (cs : List Call) (seen : List String) :=
  cs.filter fun c => Pure.piReportMissing c.id seen.toArray

def close (s : State) : List Out :=
  (missing s.pending s.seen).map Out.synthetic ++ s.held.map (fun n => Out.original (.system n))

def closed (s : State) : State := {seen := if s.pending.isEmpty then s.seen else []}

def run (s : State) : List Msg → List Out
  | [] => close s
  | m :: ms => match m with
    | .assistant _ _ stop cs =>
      if replayDrop stop then close s ++ run (closed s) ms else
        close s ++ [.original m] ++ run (if cs.isEmpty then closed s else {pending := cs}) ms
    | .user _ => close s ++ [.original m] ++ run (closed s) ms
    | .system n => if s.pending.isEmpty then .original m :: run s ms else
      run {s with held := s.held ++ [n]} ms
    | .result _ id _ => .original m :: run {s with seen := s.seen ++ [id]} ms

private def role : Msg → String
  | .assistant .. => "assistant"
  | .result .. => "toolResult"
  | .user _ => "user"
  | .system _ => "system"

private def calls : Msg → List Call | .assistant _ _ _ cs => cs | _ => []

private def test (m : Msg) (s : State) : PiReplayControl.Guard → Bool
  | .role name => role m == name
  | .dropAssistant => match m with | .assistant _ _ stop _ => replayDrop stop | _ => false
  | .pending => !s.pending.isEmpty
  | .newCalls => !(calls m).isEmpty

private def perform (m : Msg) (s : State) : PiReplayControl.Action → List Out × State
  | .clearPending => ([],{s with pending := []})
  | .clearSeen => ([],{s with seen := []})
  | .setPending => ([],{s with pending := calls m})
  | .original => ([.original m],s)
  | .addId => ([],match m with | .result _ id _ => {s with seen := s.seen ++ [id]} | _ => s)
  | .holdSystem => ([],match m with | .system n => {s with held := s.held ++ [n]} | _ => s)
  | .emitHeld => (s.held.map (fun n => .original (.system n)),s)
  | .clearHeld => ([],{s with held := []})
  | .emitMissing => ((missing s.pending s.seen).map Out.synthetic,s)

private def eval (m : Msg) (s : State) (next : State → List Out) : PiReplayControl.Code → List Out
  | .done => next s
  | .branch guard yes no => if test m s guard then eval m s next yes else eval m s next no
  | .act a k =>
    let (rows,newState) := perform m s a
    rows ++ eval m newState next k

def sourceRun (s : State) : List Msg → List Out
  | [] => eval (.user 0) s (fun _ => []) PiReplayControl.finish
  | m :: xs => eval m s (fun next => sourceRun next xs) PiReplayControl.perMessage

/-- Simulation over unbounded histories between the executable control tree
extracted from TypeScript and the state machine used in the evidence proof. -/
theorem extracted_scan_eq (s : State) (history : List Msg) : sourceRun s history = run s history := by
  induction history generalizing s with
  | nil =>
    rcases s with ⟨cs,seen,held⟩
    cases cs <;> simp [sourceRun,run,close,PiReplayControl.finish,eval,test,perform,missing]
  | cons m ms ih =>
    simp only [sourceRun,ih]
    rcases s with ⟨pending,seen,held⟩
    cases m with
    | assistant n model stop cs =>
      cases d : replayDrop stop <;> cases pending <;> cases cs <;>
        simp [run,d,PiReplayControl.perMessage,eval,test,role,calls,perform,close,closed,missing,List.append_assoc]
    | system n =>
      cases pending <;> simp [run,PiReplayControl.perMessage,eval,test,role,perform]
    | user n =>
      cases pending <;>
        simp [run,PiReplayControl.perMessage,eval,test,role,perform,close,closed,missing,List.append_assoc]
    | result n id name => simp [run,PiReplayControl.perMessage,eval,test,role,perform]

/-- Independent specification: look ahead only to the next user or assistant;
a system message never ends the evidence window. -/
def resultIds : List Msg → List String
  | .system _ :: ms => resultIds ms
  | .result _ id _ :: ms => id :: resultIds ms
  | _ => []

def expected : List Msg → List Call
  | [] => []
  | .assistant _ _ stop cs :: ms =>
    (if replayDrop stop then [] else missing cs (resultIds ms)) ++ expected ms
  | _ :: ms => expected ms

def synth : List Out → List Call := List.filterMap fun
  | .original _ => none
  | .synthetic c => some c

private theorem synth_append (a b : List Out) : synth (a ++ b) = synth a ++ synth b := by
  simp [synth]

private theorem synth_close (s : State) : synth (close s) = missing s.pending s.seen := by
  simp [synth,close,List.filterMap_map]

@[simp] private theorem synth_skip (m : Msg) (xs : List Out) : synth (.original m :: xs) = synth xs := rfl
@[simp] private theorem synth_nil : synth [] = [] := rfl
@[simp] private theorem missing_nil (xs : List String) : missing [] xs = [] := rfl

private theorem streaming_exact (s : State) (ms : List Msg) :
    synth (run s ms) = missing s.pending (s.seen ++ resultIds ms) ++ expected ms := by
  induction ms generalizing s with
  | nil => simp [run,synth_close,resultIds,expected]
  | cons m ms ih =>
    cases m with
    | assistant n model stop cs =>
      cases dropped : replayDrop stop <;> cases cs <;>
        simp [run,dropped,synth_append,synth_close,ih,closed,resultIds,expected,List.append_assoc]
    | system n =>
      cases empty : s.pending.isEmpty <;>
        simp [run,empty,ih,resultIds,expected]
    | result n id name =>
      simpa [run,synth,resultIds,expected,List.append_assoc] using ih {s with seen := s.seen ++ [id]}
    | user n =>
      simp [run,synth_append,synth_close,ih,resultIds,expected,closed]

def replay (target : Model) (adapt : Option Normalizer) (history : List Msg) :=
  sourceRun {} (normalize target adapt (fun _ => none) history)

theorem synthetic_results_exact (target : Model) (adapt : Option Normalizer) (history : List Msg) :
    synth (replay target adapt history) = expected (normalize target adapt (fun _ => none) history) := by
  simpa [replay,extracted_scan_eq,missing] using streaming_exact {} (normalize target adapt (fun _ => none) history)

/-- Each missing call produces this exact provider-visible record, in call order.
The clock supplies one reading per synthetic record. -/
def syntheticPayloads (clock : Nat → Nat) (rows : List Out) : List Lean.Json :=
  (synth rows).zipIdx.map fun (c, i) => PiReplayData.missingResult c.id c.name (clock i)

open Lean in
theorem wire_records_exact (target : Model) (adapt : Option Normalizer) (history : List Msg)
    (clock : Nat → Nat) :
    syntheticPayloads clock (replay target adapt history) =
      (expected (normalize target adapt (fun _ => none) history)).zipIdx.map fun (c, i) =>
        Json.mkObj [("role", toJson "toolResult"), ("toolCallId", toJson c.id),
          ("toolName", toJson c.name),
          ("content", Json.arr #[Json.mkObj [("type", toJson "text"), ("text", toJson "No result provided")]]),
          ("isError", toJson true), ("timestamp", toJson (clock i))] := by
  rw [syntheticPayloads, synthetic_results_exact]
  rfl

theorem missing_iff (calls : List Call) (evidence : List String) (c : Call) :
    c ∈ missing calls evidence ↔ c ∈ calls ∧ c.id ∉ evidence := by
  simp [missing,piReportMissing]

theorem reused_id_one_result (a b : Call) (shared : a.id = b.id) :
    missing [a,b] [a.id] = [] ∧ missing [a,b] [] = [a,b] := by
  simp [missing,piReportMissing,shared]

/-- Preserve the source occurrence and both identity fields of every genuine
tool result in the order the provider receives them. -/
def receipt : Msg → Option (Nat × String × String)
  | .result n id name => some (n,id,name)
  | _ => none

def realResults (xs : List Out) := xs.filterMap fun
  | .original m => receipt m
  | .synthetic _ => none

private theorem real_append (xs ys : List Out) :
    realResults (xs ++ ys) = realResults xs ++ realResults ys := by simp [realResults]

private theorem real_close (s : State) : realResults (close s) = [] := by
  simp [realResults,close,List.filterMap_map,receipt]

@[simp] private theorem original_asst (n model stop cs) (xs : List Out) :
    realResults (.original (.assistant n model stop cs) :: xs) = realResults xs := rfl
@[simp] private theorem original_user (n) (xs : List Out) :
    realResults (.original (.user n) :: xs) = realResults xs := rfl
@[simp] private theorem original_system (n) (xs : List Out) :
    realResults (.original (.system n) :: xs) = realResults xs := rfl

private theorem streaming_results (s : State) (ms : List Msg) :
    realResults (run s ms) = ms.filterMap receipt := by
  induction ms generalizing s with
  | nil => simp [run,real_close]
  | cons m ms ih =>
    cases m with
    | assistant n model stop cs =>
      cases dropped : replayDrop stop <;>
        simp [run,dropped,real_append,real_close,ih,List.filterMap_cons,receipt]
    | user n =>
      simp [run,real_append,real_close,ih,List.filterMap_cons,receipt]
    | system n =>
      cases empty : s.pending.isEmpty <;> simp [run,empty,ih,List.filterMap_cons,receipt]
    | result n id name =>
      change (n,id,name) :: realResults (run {s with seen := s.seen ++ [id]} ms) = (n,id,name) :: ms.filterMap receipt
      rw [ih]

theorem actual_results_preserved (target : Model) (adapt : Option Normalizer) (history : List Msg) :
    realResults (replay target adapt history) =
      (normalize target adapt (fun _ => none) history).filterMap receipt := by
  simpa [replay,extracted_scan_eq] using streaming_results {} (normalize target adapt (fun _ => none) history)

theorem one_result_covers_reused_id (model : Model) (adapt : Option Normalizer) (a b : Call)
    (sameId : a.id = b.id) (actualName : String) :
    synth (replay model adapt [.assistant 0 model "toolUse" [a,b], .result 1 a.id actualName]) = [] := by
  rw [synthetic_results_exact]
  simp [normalize,replaySame,replayMapResult,expected,replayDrop,resultIds,missing,piReportMissing,sameId]

theorem no_adapter_ids_unchanged (target : Model) (history : List Msg) :
    normalize target none (fun _ => none) history = history := by
  induction history with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | assistant n src stop cs =>
      cases h : replaySame src.provider src.api src.id target.provider target.api target.id <;> simp [normalize,h,ih]
    | _ => simp [normalize,replayMapResult,ih]

end HarnessSecurity.PiReplay
