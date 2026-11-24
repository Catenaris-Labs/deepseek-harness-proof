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

/-- Contextual substitution compares entire Host states, not just local
    observations. The two executions take their own decisions independently. -/
def hostedProjection {m : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement m spec) (client : HostClient α ε) :
    Smh.Refinement (hostedComponent m r.state client some)
      (hostedComponent spec id client r.event) where
  state st := (st.1,r.state st.2)
  event := some
  init := Prod.ext rfl r.init
  step := by
    intro ⟨h,s⟩ op
    simp [hostedComponent,r.runFrom]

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

theorem installed_is_local (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ)
    (decode : δ → Option ε) (h : SessionId → SessionState × σ) (watch : SessionId)
    (xs : List (SessionId × ComponentIngress δ)) (apart : ∀ e ∈ xs, e.1 ≠ watch) :
    ((installed m view port decode).runFrom h xs) watch = h watch := by
  induction xs generalizing h with
  | nil => rfl
  | cons e es ih =>
    have ne := (apart e (by simp)).symm
    exact (ih _ (fun x hx => apart _ (by simp [hx]))).trans (by simp [installed,putAt,ne])

def installedProjection {m : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement m spec) (port : ComponentPort α ε) :
    Smh.Refinement (installed m r.state port some) (installed spec id port r.event) where
  state h sid := ((h sid).1,r.state (h sid).2)
  event := some
  init := funext fun _ => Prod.ext rfl r.init
  step h e := by
    funext sid
    by_cases owner : sid = e.1
    · subst sid
      have update (feed : List ε) :
          r.state (if port.lifetime.admits (h e.1).1 then m.runFrom (h e.1).2 feed else (h e.1).2) =
          (if port.lifetime.admits (h e.1).1 then spec.runFrom (r.state (h e.1).2) (feed.filterMap r.event)
           else r.state (h e.1).2) := by split <;> simp [r.runFrom]
      simp [installed,putAt,installedStep,portTransition,update,apply_ite r.state,r.init,r.runFrom]
    · simp [installed,putAt,owner]

/-- Erase a typed boundary to the native actions it actually issued. Account
    for suppressed publications and for state-dependent routing at each step. -/
def commits (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ) (decode : δ → Option ε)
    (h : SessionId → SessionState × σ) : List (SessionId × ComponentIngress δ) → List RoutedOp
  | [] => []
  | (sid,input) :: xs =>
    let out := (portTransition m view port decode (h sid) input).1
    (out.map (fun op => RoutedOp.mk sid op)).toList ++
      commits m view port decode ((installed m view port decode).step h (sid,input)) xs

theorem erases_to_hostJournal (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ)
    (decode : δ → Option ε) (h : SessionId → SessionState × σ) (xs : List (SessionId × ComponentIngress δ)) :
    (fun sid => ((installed m view port decode).runFrom h xs sid).1) =
      hostJournal.runFrom (fun sid => (h sid).1) (commits m view port decode h xs) := by
  induction xs generalizing h with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨owner,input⟩ := e
    change (fun sid => ((installed m view port decode).runFrom _ xs sid).1) = _
    rw [ih]
    simp only [commits,Smh.Machine.runFrom,List.foldl_append]
    apply congrArg (fun init => List.foldl hostJournal.step init _)
    funext sid
    by_cases same : sid = owner <;>
      cases e : (portTransition m view port decode (h owner) input).1 <;>
      simp [installed,installedStep,hostJournal,putAt,same,e]

theorem native_inputs_erase_exactly (m : Smh.Machine σ ε) (view : σ → α) (port : ComponentPort α δ)
    (decode : δ → Option ε) (h : SessionId → SessionState × σ) (xs : List RoutedOp) :
    commits m view port decode h (xs.map (fun e => (e.session,.host e.op))) = xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons e xs ih => simp [commits,portTransition,ih]

theorem commits_agree {m : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement m spec) (port : ComponentPort α ε) (h : SessionId → SessionState × σ)
    (xs : List (SessionId × ComponentIngress ε)) :
    commits m r.state port some h xs =
      commits spec id port r.event ((installedProjection r port).state h) xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨sid,input⟩ := e
    have stepEq := (installedProjection r port).step h (sid,input)
    change (installedProjection r port).state ((installed m r.state port some).step h (sid,input)) =
      (installed spec id port r.event).step ((installedProjection r port).state h) (sid,input) at stepEq
    simp only [commits,ih,stepEq]
    cases input <;> simp [portTransition,installedProjection,apply_ite r.state,r.runFrom] <;> rfl

def InstalledAgreement {m : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement m spec) : Prop :=
  ∀ (port : ComponentPort α ε) (h : SessionId → SessionState × σ) (xs : List (SessionId × ComponentIngress ε)) sid,
    let actual := ((installed m r.state port some).runFrom h xs) sid
    let abstractHost := fun j => ((h j).1,r.state (h j).2)
    commits m r.state port some h xs = commits spec id port r.event abstractHost xs ∧
      (actual.1,r.state actual.2) = ((installed spec id port r.event).runFrom abstractHost xs) sid

theorem installInHost {m : Smh.Machine σ ε} {spec : Smh.Machine α δ} (r : Smh.Refinement m spec) :
    InstalledAgreement r := by
  intro port h xs sid
  refine ⟨commits_agree r port h xs,?_⟩
  have eqn := congrFun ((installedProjection r port).runFrom xs h) sid
  simpa only [installedProjection,List.filterMap_some] using eqn

/-- Quantifies over arbitrary initial Host/component states, event prefixes,
    origins, schedules and clients. The client receives no private state. -/
def HostSubstitution {m : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement m spec) : Prop :=
  InstalledAgreement r ∧ ∀ (client : HostClient α ε) h s (events : List RoutedOp),
    let actual := (hostedComponent m r.state client some).runFrom (h,s) events
    let expected := (hostedComponent spec id client r.event).runFrom (h,r.state s) events
    (actual.1,r.state actual.2) = expected

theorem substituteInHost {m : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement m spec) : HostSubstitution r := by
  refine ⟨installInHost r,?_⟩
  intro client h s events
  simpa [hostedProjection] using (hostedProjection r client).runFrom events (h,s)

/-- A direct session projection remains valid across any number of insertions
    of sibling events at any point, including before the first local event. -/
theorem scoped_interleaving {m : Smh.Machine σ ε} (r : Smh.Refinement sessionMachine m)
    (sid : SessionId) (h : SessionId → SessionState) (a b : List RoutedOp)
    (same : a.filterMap (journalProjection sid).event = b.filterMap (journalProjection sid).event) :
    r.state ((hostJournal.runFrom h a) sid) = r.state ((hostJournal.runFrom h b) sid) := by
  have ha := (journalProjection sid).runFrom a h
  have hb := (journalProjection sid).runFrom b h
  rw [same] at ha
  exact congrArg r.state (ha.trans hb.symm)

/-- Independent replay after selecting a session out of the whole Host.
    States are not required to be initial or even reachable. -/
def HostReplayLaw {m : Smh.Machine σ ε} (r : Smh.Refinement hostJournal m) : Prop :=
  ∀ h (events : List RoutedOp),
    r.state (hostJournal.runFrom h events) = m.runFrom (r.state h) (events.filterMap r.event)

theorem replayInHost {m : Smh.Machine σ ε} (r : Smh.Refinement hostJournal m) :
    HostReplayLaw r := fun h events => r.runFrom events h

/-- A stronger statement for a native binding: replay the *concrete* unit on
    decoded Host input and compare directly with a field in the original Host.
    The initial agreement is sufficient at every prefix; no feedback adapter
    and no equality hypothesis about later observations are needed. -/
def NativeAgreement {component : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement component spec) (native : Smh.Refinement sessionMachine spec)
    (read : SessionOp → Option ε) : Prop :=
  ∀ (sid : SessionId) h s (ops : List RoutedOp), native.state (h sid) = r.state s →
    native.state ((hostJournal.runFrom h ops) sid) =
      r.state (component.runFrom s (ops.filterMap (fun op => ((journalProjection sid).event op).bind read)))

theorem nativeAgreement {component : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement component spec) (native : Smh.Refinement sessionMachine spec)
    (read : SessionOp → Option ε) (wire : ∀ op, (read op).bind r.event = native.event op) :
    NativeAgreement r native read := by
  intro sid h s ops initial
  have left := ((journalProjection sid).trans native).runFrom ops h
  change native.state ((hostJournal.runFrom h ops) sid) = _ at left
  rw [left,r.runFrom]
  change spec.runFrom (native.state (h sid)) _ = spec.runFrom (r.state s) _
  rw [initial,List.filterMap_filterMap]
  apply congrArg (spec.runFrom (r.state s))
  apply congrArg (fun f => List.filterMap f ops)
  funext op
  change ((journalProjection sid).event op).bind native.event =
    (((journalProjection sid).event op).bind read).bind r.event
  cases gate : (journalProjection sid).event op with
  | none => rfl
  | some e => exact (wire e).symm

/-- A section is sufficient when the native event already carries every public
    parameter. For byte-oriented sources use the actual raw chunk instead. -/
theorem nativeBySection {component : Smh.Machine σ ε} {spec : Smh.Machine α δ}
    (r : Smh.Refinement component spec) (native : Smh.Refinement sessionMachine spec)
    (input : δ → ε) (rightInverse : ∀ e, r.event (input e) = some e) :
    NativeAgreement r native (fun op => (native.event op).map input) := by
  apply nativeAgreement
  intro op
  cases ev : native.event op <;> simp [rightInverse]

end Model
