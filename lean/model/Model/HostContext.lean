import Model.Session


namespace Model

/-- A client sees the published component view. Delivery can depend on the
    pre-event Host (e.g. an open call); feedback can depend on the new view
    and the Host after processing the external event. Both get the routed ID. -/
structure HostClient (view event : Type) where
  deliver : (SessionId → SessionState) → view → RoutedOp → List event
  feedback : (SessionId → SessionState) → view → RoutedOp → List RoutedOp

/-- Run the real Host transition on every input; run any resulting Host
    actions in order. Feedback is an internal microstep of this boundary. -/
def hostedComponent (m : Smh.Machine σ ε) (observe : σ → α) (client : HostClient α δ)
    (decode : δ → Option ε) : Smh.Machine ((SessionId → SessionState) × σ) RoutedOp where
  init := (hostJournal.init,m.init)
  step st op :=
    let delivered := client.deliver st.1 (observe st.2) op
    let localState := m.runFrom st.2 (delivered.filterMap decode)
    let next := hostJournal.step st.1 op
    (hostJournal.runFrom next (client.feedback next (observe localState) op),localState)

/-- Typed notifications such as the browser mount generation can originate
    outside the persisted Host journal. Keep them distinct from native events. -/
inductive ComponentIngress (ε : Type)
  | host (op : SessionOp)
  | component (input : ε)

inductive ComponentLifetime | persistent | process | invocation (call : CardOccurrence)

def ComponentLifetime.admits (life : ComponentLifetime) (s : SessionState) : Bool :=
  match life with | .invocation k => liveOccurrence s k | _ => true

def ComponentLifetime.discard (life : ComponentLifetime) (next : SessionState) (event : Option SessionOp) : Bool :=
  match life, event with
  | .persistent, _ => false
  | _, some .restart => true
  | .invocation k, _ => !liveOccurrence next k
  | _, _ => false

structure ComponentPort (α ε : Type) where
  lifetime : ComponentLifetime
  receive : SessionState → SessionOp → List ε
  publish : SessionState → α → ε → Option SessionOp

/-- Each session owns its own component instance. Native actions always go
    through sessionStep. An admitted component notification may publish one
    action according to its new public state, routed only to this session. -/
def portTransition (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ)
    (decode : δ → Option ε) (st : SessionState × σ) (input : ComponentIngress δ) : Option SessionOp × σ :=
  let allowed := port.lifetime.admits st.1
  let feed := match input with | .host op => port.receive st.1 op | .component e => [e]
  let updated := if allowed then m.runFrom st.2 (feed.filterMap decode) else st.2
  let event := match input with
    | .host op => some op
    | .component e => if allowed then port.publish st.1 (view updated) e else none
  (event,updated)

def installedStep (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ)
    (decode : δ → Option ε) (st : SessionState × σ) (input : ComponentIngress δ) : SessionState × σ :=
  let (event,updated) := portTransition m view port decode st input
  let sess := event.elim st.1 (sessionStep st.1)
  (sess,if port.lifetime.discard sess event then m.init else updated)

def installed (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ) (decode : δ → Option ε) :
    Smh.Machine (SessionId → SessionState × σ) (SessionId × ComponentIngress δ) where
  init := fun _ => ({},m.init)
  step host input := putAt host input.1 (installedStep m view port decode (host input.1) input.2)

/-- Erase a typed boundary to the native actions it actually issued. Account
    for suppressed publications and for state-dependent routing at each step. -/
def commits (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ) (decode : δ → Option ε)
    (h : SessionId → SessionState × σ) : List (SessionId × ComponentIngress δ) → List RoutedOp
  | [] => []
  | (sid,input) :: xs =>
    let out := (portTransition m view port decode (h sid) input).1
    (out.map (fun op => RoutedOp.mk sid op)).toList ++
      commits m view port decode ((installed m view port decode).step h (sid,input)) xs

end Model
