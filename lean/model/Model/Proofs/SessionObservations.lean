import Model.SessionObservations
import Model.Session
import Model.Proofs.Session

namespace Model

theorem same_protocol_trace {a : Smh.Machine σ ε} {b : Smh.Machine τ δ} {p : Smh.Machine υ γ}
    (ar : Smh.Refinement a p) (br : Smh.Refinement b p) (xs : List ε) (ys : List δ)
    (same : xs.filterMap ar.event = ys.filterMap br.event) :
    ar.state (a.run xs) = br.state (b.run ys) := by rw [ar.run,br.run,same]

def jobBufferProjection (k : CardOccurrence) (job : JobId) : Smh.Refinement
    (sessionProtocol (startSessionJob k job) (fun e : FollowOp => match e with
      | .crash => .restart | op => .signal k (.job job op)))
    (followBuffer (some (true,[]))) where
  state s := (s.surfaces k).jobs job
  event := some
  init := by simp [sessionProtocol,startSessionJob,sessionStep,surfaceStep,putAt,followBuffer,liveOccurrence,insertRun]
  step s e := by
    cases e <;> simp [sessionProtocol,sessionStep,surfaceStep,putAt,followBuffer,restartSurface]

def receiptProjection (p : PromptIdentity) : Smh.Refinement
    (sessionProtocol {} (fun submit : Bool => if submit then .submit p true else .restart))
    receiptIndex where
  state s := s.prompts.any (fun r => r.identity.requestId == p.requestId)
  event := some
  init := rfl
  step s e := by
    cases e <;> simp [sessionProtocol,sessionStep,receiptIndex,List.any_map,Function.comp_def]
    split <;> simp_all

def reviewProjection (k : CardOccurrence) : Smh.Refinement
    (inFlightProtocol k {} SurfaceOp.reviewResult) (reviewedDispatch true) where
  state s := (s.val.surfaces k).dispatch
  event := some
  init := rfl
  step s e := by simp [inFlightProtocol,sessionStep,putAt,s.property,surfaceStep]

def consentProjection (k : CardOccurrence) (p : CallPolicy) : Smh.Refinement
    (inFlightProtocol k p SurfaceOp.grantLevel) (orderedConsent p.levels) where
  state s := (s.val.surfaces k).consent
  event := some
  init := rfl
  step s e := by simp [inFlightProtocol,sessionStep,putAt,s.property,surfaceStep,orderedConsent]

def tokenProjection (k : CardOccurrence) (id root : ToolCallId) (name : String) (parent : Option Nat) (token : Nat) : Smh.Refinement
    (inFlightProtocol k {} (fun next => .ptcEnter id name next))
    (tokenLineage (root,parent,token)) where
  state s := (root,match (s.val.surfaces k).tokens with
    | [] => (parent,token) | last :: rest => (some (rest.head?.getD token),last))
  event := some
  init := rfl
  step s e := by
    cases h : (s.val.surfaces k).tokens <;> simp [inFlightProtocol,sessionStep,surfaceStep,putAt,s.property,tokenLineage,h]

end Model
