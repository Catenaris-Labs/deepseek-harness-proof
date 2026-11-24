import Model.SessionInterleavings
import Model.SessionObservations


namespace Model

/-- These are the only inputs from other components needed to admit a signal.
    The reduced machine has no inbox, callback history, job output or filesystem. -/
@[ext] structure CallDirectory where
  runs : CardOccurrence → Option RunSlot := fun _ => none
  asks : ApprovalId → Option ApprovalRecord := fun _ => none
  issuer : CardOccurrence → String := fun _ => "owner"

def directory (s : SessionState) : CallDirectory :=
  ⟨s.runs,s.asks,fun k => (s.surfaces k).policy.issuingPeer⟩

/-- Supply the domain of the existing admission predicates. Unobserved
    fields are empty; the commutation proofs below quantify over arbitrary
    contents of those fields in the original session. -/
def CallDirectory.inputs (a : CallDirectory) : SessionState :=
  {runs := a.runs, asks := a.asks, surfaces := fun k => {policy := {issuingPeer := a.issuer k}}}

def runBookStep (runs : CardOccurrence → Option RunSlot) (op : SessionOp) :=
  let update := fun k (f : RunSlot → RunSlot) => putAt runs k ((runs k).map f)
  let insert := fun k slot => putAt runs k ((runs k).or (some slot))
  match op with
  | .batch t n cs => if (cs.map Prod.fst).Nodup then cs.foldl (addBatchSlot t n) runs else runs
  | .declare k h => insert k {declared := h,root := k.callId}
  | .spawn p n t i h => match runs p with
    | none => runs
    | some parent => insert (childOccurrence p n t i) {declared := h,parent := some p,root := parent.root}
  | .start k h => update k fun r =>
      if r.result.isNone && r.phase == ChildPhase.running then {r with started := r.started.or (some h)} else r
  | .result k failed vs => update k fun r => {r with result := r.result.or (some (.returned failed vs))}
  | .stop k => update k RunSlot.stop
  | .finish k v => update k fun r => {r with phase := finishChild v r.phase}
  | .restart => fun k => (runs k).map RunSlot.close
  | _ => runs

def decisionStep (d : CallDirectory) : SessionOp → ApprovalId → Option ApprovalRecord
  | .ask k id => if (d.runs k).any (fun r => r.phase == ChildPhase.running) then
      putAt d.asks id ((d.asks id).or (some ⟨k,none⟩)) else d.asks
  | .signal k op => decidePeer d.inputs k op
  | .answer id v => putAt d.asks id ((d.asks id).map fun a => {a with decision := a.decision.or (some v)})
  | .stop k => fun id => (d.asks id).map fun a => if a.owner = k then closeApproval a else a
  | .restart => fun id => (d.asks id).map closeApproval
  | _ => d.asks

def directoryStep (d : CallDirectory) (op : SessionOp) : CallDirectory :=
  ⟨runBookStep d.runs op,decisionStep d op,d.issuer⟩

inductive SurfaceChange | signal (op : SurfaceOp) | stop | restart

def surfaceChange (d : CallDirectory) (k : CardOccurrence) : SessionOp → Option SurfaceChange
  | .signal j op => if k = j && acceptsSignal d.inputs k op then some (.signal op) else none
  | .stop j => if k = j then some .stop else none
  | .restart => some .restart
  | _ => none

def advanceSurface (s : CallSurface) : Option SurfaceChange → CallSurface
  | none => s
  | some (.signal op) => surfaceStep s op
  | some .stop => closeSurface s
  | some .restart => restartSurface s

def guardInput (k : CardOccurrence) : SessionOp → Option Bool
  | .signal j (.guard denied) => if k = j then some denied else none
  | _ => none

def surfaceMachine (k : CardOccurrence) : Smh.Machine (CallDirectory × CallSurface) SessionOp :=
  ⟨({},{}), fun (d,v) e => (directoryStep d e,advanceSurface v (surfaceChange d k e))⟩

/-- Inbox changes depend on request IDs and lifecycle events, including
    redelivery and crash, independently of any provider/tool events. -/
def promptStep (rows : List PromptRow) : SessionOp → List PromptRow
  | .submit p target => if rows.any (fun r => r.identity.requestId == p.requestId) then rows
      else rows ++ [⟨p,target,.queued⟩]
  | .steer id part => steerRows id part rows
  | .claim turn => claimRows turn rows
  | .recordUser p => rows.map fun r => if r.identity = p && r.place == .claimed then {r with place := .recorded} else r
  | .restart => rows.map fun r => {r with place := (promptJournal true).step r.place .restart}
  | _ => rows

def logStep (st : List CallLogAction × List CardOccurrence) : SessionOp → List CallLogAction × List CardOccurrence
  | .batch t n cs =>
    let ids := cs.map Prod.fst
    if ids.Nodup then (st.1 ++ ids.map (fun id => ⟨true,id⟩),st.2 ++ ids.map (fun id => ⟨t,n,id⟩)) else st
  | .result k _ _ => (if k ∈ st.2 then st.1 ++ [⟨false,k.callId⟩] else st.1,st.2.erase k)
  | .restart => (st.1 ++ st.2.map (fun k => ⟨false,k.callId⟩),[])
  | _ => st

def domainServices (st : CallDirectory × Services) (e : SessionOp) : CallDirectory × Services :=
  let (d,sv) := st
  let next := match e with
    | .commandWrite k id root path bs =>
      if permittedWrite {d.inputs with services := sv} k id root path then
        serviceStep (liveOccurrence d.inputs) sv (.store (commandFile root path) (some bs)) else sv
    | .service op => serviceStep (liveOccurrence d.inputs) sv op
    | .stop k => stopService sv k
    | .restart => restartServices sv
    | _ => sv
  (directoryStep d e,next)

def transferStep (st : TransferState) : SessionOp → TransferState
  | .fileEvent e => transferMachine.step st e
  | .restart => {st with snapshot := none}
  | _ => st

/-- A domain has a smaller state and handles the full SessionOp alphabet.
    The representative is only a way to evaluate existing read-only unit
    accessors. No replay step uses it to recover the discarded session. -/
structure SessionSlice (σ : Type) where
  machine : Smh.Machine σ SessionOp
  projection : Smh.Refinement sessionMachine machine
  allEvents : ∀ e, projection.event e = some e
  representative : σ → SessionState

/-- Existing in-flight accessors have a dependent domain. Make retirement or
    non-registration observable explicitly when evaluating the whole trace. -/
def whenLive (k : CardOccurrence) (read : {s : SessionState // liveOccurrence s k = true} → α)
    (s : SessionState) : Option α := if h : liveOccurrence s k then some (read ⟨s,h⟩) else none

end Model
