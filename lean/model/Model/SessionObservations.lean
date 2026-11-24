import Model.Session


namespace Model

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

def startSessionJob (k : CardOccurrence) (job : JobId) :=
  sessionStep (sessionStep {} (.declare k ⟨"job",""⟩)) (.signal k (.jobStarted job))

/-- Restrict the input alphabet to signals of an already declared, live call.
    The dependent state preserves the real session transition and its liveness
    witness. Stop and restart are outside this specialized alphabet. -/
def inFlightProtocol (k : CardOccurrence) (p : CallPolicy) (encode : ε → SurfaceOp) :
    Smh.Machine {s : SessionState // liveOccurrence s k = true} ε where
  init := ⟨{runs := fun j => if j = k then some {declared := ⟨"",""⟩, root := k.callId} else none
            surfaces := fun _ => {policy := p}}, by simp [liveOccurrence]⟩
  step s e := ⟨sessionStep s.val (.signal k (encode e)),s.property⟩

end Model
