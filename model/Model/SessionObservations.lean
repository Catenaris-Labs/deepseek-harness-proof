import Model.Session

namespace Model

/-- Non-durable trace instrumentation. The live state advances via sessionStep
    even for an input that none of the trace subscribers consume. -/
structure ObservedSession where
  live : SessionState := {}
  newestFirst : List SessionOp := []

def observedSession : Smh.Machine ObservedSession SessionOp where
  init := {}
  step s e := ⟨sessionStep s.live e, e :: s.newestFirst⟩

def liveProjection : Smh.Refinement observedSession sessionMachine where
  state := ObservedSession.live
  event := some
  init := rfl
  step _ _ := rfl

/-- A monitor of attempted inputs. Any reducer and decoder satisfy this
    recording law, including a decoder that accepts inputs ignored by the
    session. A comparison with live state requires a separate semantic proof. -/
def observeSession (m : Smh.Machine σ ε) (read : SessionOp → Option ε) :
    Smh.Refinement observedSession m where
  state s := m.run (s.newestFirst.reverse.filterMap read)
  event := read
  init := rfl
  step s e := by
    cases h : read e <;> simp [observedSession,Smh.Machine.run,Smh.Machine.runFrom,
      List.filterMap_append,List.foldl_append,h]

def observeUnit {source : Smh.Machine σ ε} {target : Smh.Machine τ δ}
    (r : Smh.Refinement source target) (decode : SessionOp → Option ε) :
    Smh.Refinement observedSession target := (observeSession source decode).trans r

def onSurface (k : CardOccurrence) (read : SurfaceOp → Option ε) : SessionOp → Option ε
  | .signal j e => if j = k then read e else none
  | _ => none

/-- Compute the same protocol state from a live occurrence field and a
    detailed unit reducer on the unit's entire input trace. -/
def surfaceProjection (k : CardOccurrence) (m : Smh.Machine σ ε) (view : CallSurface → σ)
    (encode : ε → SurfaceOp) (initial : view {} = m.init)
    (step : ∀ s e, view (surfaceStep s (encode e)) = m.step (view s) e)
    (free : ∀ s e, acceptsSignal s k (encode e) = true := by intros; rfl) :
    Smh.Refinement (sessionProtocol {} (fun e => .signal k (encode e))) m where
  state s := view (s.surfaces k)
  event := some
  init := initial
  step s e := by
    simp only [sessionProtocol,sessionStep,putAt,applySignal,free s e,↓reduceIte]
    exact step (s.surfaces k) e

theorem same_protocol_trace {a : Smh.Machine σ ε} {b : Smh.Machine τ δ} {p : Smh.Machine υ γ}
    (ar : Smh.Refinement a p) (br : Smh.Refinement b p) (xs : List ε) (ys : List δ)
    (same : xs.filterMap ar.event = ys.filterMap br.event) :
    ar.state (a.run xs) = br.state (b.run ys) := by rw [ar.run,br.run,same]

def startSessionJob (k : CardOccurrence) (job : JobId) :=
  sessionStep (sessionStep {} (.declare k ⟨"job",""⟩)) (.signal k (.jobStarted job))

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

/-- Restrict the input alphabet to signals of an already declared, live call.
    The dependent state preserves the real session transition and its liveness
    witness. Stop and restart are outside this specialized alphabet. -/
def inFlightProtocol (k : CardOccurrence) (p : CallPolicy) (encode : ε → SurfaceOp) :
    Smh.Machine {s : SessionState // liveOccurrence s k = true} ε where
  init := ⟨{runs := fun j => if j = k then some {declared := ⟨"",""⟩, root := k.callId} else none
            surfaces := fun _ => {policy := p}}, by simp [liveOccurrence]⟩
  step s e := ⟨sessionStep s.val (.signal k (encode e)),s.property⟩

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
