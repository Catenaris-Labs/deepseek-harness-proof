import Model.Session

namespace Model

/-- One legacy observation window fixes the occurrence and approval ID of each
    tracked invocation. Independent sessions may use the same IDs. Claims
    observe the inbox of one session, as in the single-queue system model. -/
structure JournalScope where
  keys : List InvocationKey
  inbox : SessionId
  occurrence : InvocationKey → CardOccurrence
  ticket : InvocationKey → ApprovalId
  publicId : ∀ k, (occurrence k).callId = k.callId
  uniqueTicket : ∀ i ∈ keys, ∀ j ∈ keys, i.sessionId = j.sessionId → ticket i = ticket j → i = j

def JournalScope.route (b : JournalScope) : SystemEvent → RoutedOp
  | .answer e => ⟨e.key.sessionId, .answer (b.ticket e.key) e.decision⟩
  | .stop k => ⟨k.sessionId, .stop (b.occurrence k)⟩
  | .finish k v => ⟨k.sessionId, .finish (b.occurrence k) v⟩
  | .claim t => ⟨b.inbox, .claim t⟩

def JournalScope.allowed (b : JournalScope) : SystemEvent → Prop
  | .answer e => e.key ∈ b.keys
  | .stop k | .finish k _ => k ∈ b.keys
  | .claim _ => True

theorem claim_queues (rs : List PromptRow) (t : Bool) :
    queuedAt (claimRows t rs) true = [] ∧
    queuedAt (claimRows t rs) false = (claimInbox t (queuedAt rs true) (queuedAt rs false)).2 := by
  induction rs generalizing t with
  | nil => cases t <;> exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨st, turn⟩ := ih true
    obtain ⟨sf, ordinary⟩ := ih false
    cases r with | mk id target place =>
      cases place <;> cases target <;> cases t <;>
        simp_all [queuedAt, claimRows, claimInbox]

abbrev JournalHost := SessionId → SessionState

def JournalScope.view (b : JournalScope) (h : JournalHost) : SystemState PromptIdentity where
  decisions k := if k ∈ b.keys then ((h k.sessionId).asks (b.ticket k)).bind ApprovalRecord.decision else none
  children k := if k ∈ b.keys then (((h k.sessionId).runs (b.occurrence k)).map RunSlot.phase).getD .running else .running
  waiting := (queuedAt (h b.inbox).prompts true, queuedAt (h b.inbox).prompts false)

/-- Ask ownership and run existence are required only when entering the observation
    window. Decisions and phases can have any values. -/
def AtCall (b : JournalScope) (h : JournalHost) (k : InvocationKey) (v : ChildView) : Prop :=
  ∃ r, (h k.sessionId).runs (b.occurrence k) = some r ∧ r.phase = v.phase ∧
       (h k.sessionId).asks (b.ticket k) = some ⟨b.occurrence k, v.decision⟩

private theorem slot_stop_phase (r : RunSlot) : r.stop.phase = stopChild r.phase := by
  cases hp : r.phase <;> simp [RunSlot.stop,hp,stopChild]

private theorem at_step (b : JournalScope) (h : JournalHost) (s : SystemState PromptIdentity)
    (k : InvocationKey) (tracked : k ∈ b.keys) (atKey : AtCall b h k (childView s k))
    (e : SystemEvent) (ok : b.allowed e) :
    AtCall b (hostJournal.step h (b.route e)) k (childView ((system s).step s e) k) := by
  obtain ⟨r,run,phase,ask⟩ := atKey
  change r.phase = s.children k at phase
  change (h k.sessionId).asks (b.ticket k) = some ⟨b.occurrence k, s.decisions k⟩ at ask
  have apart (j : InvocationKey) (hj : j ∈ b.keys) (ne : k ≠ j) (sid : k.sessionId = j.sessionId) :
      b.ticket k ≠ b.ticket j ∧ b.occurrence k ≠ b.occurrence j := by
    refine ⟨fun eq => ne (b.uniqueTicket k tracked j hj sid eq), fun eq => ne ?_⟩
    have cid := congrArg CardOccurrence.callId eq
    rw [b.publicId,b.publicId] at cid
    cases k; cases j; simp_all
  cases e with
  | claim t =>
    exact ⟨r, by by_cases sid : k.sessionId = b.inbox <;> simpa [hostJournal, JournalScope.route, putAt, sid, sessionStep] using run,
      phase, by by_cases sid : k.sessionId = b.inbox <;> simpa [hostJournal, JournalScope.route, putAt, sid, sessionStep,childView,system] using ask⟩
  | answer a =>
    by_cases eq : k = a.key
    · subst k
      exact ⟨r, by simpa [hostJournal,JournalScope.route,putAt,sessionStep] using run, phase,
        by simp [hostJournal,JournalScope.route,putAt,sessionStep,ask,childView,system,approvals]⟩
    · by_cases sid : k.sessionId = a.key.sessionId
      · obtain ⟨ticket,_⟩ := apart _ ok eq sid
        refine ⟨r,?_,phase,?_⟩ <;>
          simp_all [hostJournal,JournalScope.route,putAt,sessionStep,childView,system,approvals]
      · exact ⟨r, by simpa [hostJournal,JournalScope.route,putAt,sid] using run,phase,
          by simpa [hostJournal,JournalScope.route,putAt,sid,childView,system,approvals,eq] using ask⟩
  | stop j =>
    by_cases eq : k = j
    · subst j
      refine ⟨r.stop,?_,?_,?_⟩ <;>
        simp [hostJournal,JournalScope.route,putAt,sessionStep,run,updateRun,slot_stop_phase,phase,
          ask,closeApproval,childView,system,approvals]
    · by_cases sid : k.sessionId = j.sessionId
      · obtain ⟨_,occ⟩ := apart _ ok eq sid
        refine ⟨r,?_,?_,?_⟩ <;> simp_all [hostJournal,JournalScope.route,putAt,sessionStep,updateRun,childView,system,approvals]
      · refine ⟨r,?_,?_,?_⟩ <;> simp_all [hostJournal,JournalScope.route,putAt,childView,system,approvals]
  | finish j v =>
    by_cases eq : k = j
    · subst j
      refine ⟨{r with phase := finishChild v r.phase},?_,?_,?_⟩ <;>
        simp [hostJournal,JournalScope.route,putAt,sessionStep,updateRun,run,phase,ask,childView,system]
    · by_cases sid : k.sessionId = j.sessionId
      · obtain ⟨_,occ⟩ := apart _ ok eq sid
        refine ⟨r,?_,?_,?_⟩ <;> simp_all [hostJournal,JournalScope.route,putAt,sessionStep,updateRun,childView,system]
      · refine ⟨r,?_,?_,?_⟩ <;> simp_all [hostJournal,JournalScope.route,putAt,childView,system]

def JournalScope.ready (b : JournalScope) (h : JournalHost) :=
  ∀ k ∈ b.keys, AtCall b h k (childView (b.view h) k)

private theorem observed_call (atKey : AtCall b h k v) (tracked : k ∈ b.keys) :
    childView (b.view h) k = v := by
  obtain ⟨r,run,phase,ask⟩ := atKey
  cases v
  simp_all [childView, JournalScope.view]

private theorem routed_ready (b : JournalScope) (h : JournalHost) (ready : b.ready h)
    (e : SystemEvent) (ok : b.allowed e) : b.ready (hostJournal.step h (b.route e)) := by
  intro k tracked
  have next := at_step b h (b.view h) k tracked (ready k tracked) e ok
  rwa [observed_call next tracked]

/-- Restrict only the event alphabet and the initial window. Every step still goes
    through the host's own session routing and journal transition. -/
def scopedHost (b : JournalScope) (initial : {h // b.ready h}) :
    Smh.Machine {h // b.ready h} {e // b.allowed e} where
  init := initial
  step h e := ⟨hostJournal.step h.val (b.route e.val), routed_ready b _ h.property _ e.property⟩

private theorem waiting_step (b : JournalScope) (h : JournalHost) (e : SystemEvent) :
    (b.view (hostJournal.step h (b.route e))).waiting =
      ((system (b.view h)).step (b.view h) e).waiting := by
  cases e with
  | claim t =>
    obtain ⟨a,z⟩ := claim_queues (h b.inbox).prompts t
    simp [JournalScope.view,hostJournal,JournalScope.route,putAt,sessionStep,system,inboxClaims,a,z]
  | answer a => by_cases eq : b.inbox = a.key.sessionId <;>
      simp [JournalScope.view,hostJournal,JournalScope.route,putAt,eq,sessionStep,system]
  | stop j => by_cases eq : b.inbox = j.sessionId <;>
      simp [JournalScope.view,hostJournal,JournalScope.route,putAt,eq,sessionStep,updateRun,system]
  | finish j v => by_cases eq : b.inbox = j.sessionId <;>
      simp [JournalScope.view,hostJournal,JournalScope.route,putAt,eq,sessionStep,updateRun,system]

private theorem outside_view (b : JournalScope) (h : JournalHost) (k : InvocationKey)
    (outside : k ∉ b.keys) (e : SystemEvent) (ok : b.allowed e) :
    childView ((system (b.view h)).step (b.view h) e) k = ⟨none,.running⟩ := by
  cases e with
  | claim => simp [childView,system,JournalScope.view,outside]
  | answer a =>
    have ne : k ≠ a.key := fun eq => outside (eq ▸ ok)
    simp [childView,system,approvals,ne,JournalScope.view,outside]
  | stop j =>
    have ne : k ≠ j := fun eq => outside (eq ▸ ok)
    simp [childView,system,approvals,putAt,ne,JournalScope.view,outside]
  | finish j =>
    have ne : k ≠ j := fun eq => outside (eq ▸ ok)
    simp [childView,system,putAt,ne,JournalScope.view,outside]

private theorem systemState_ext {s t : SystemState α}
    (call : ∀ k, childView s k = childView t k) (waiting : s.waiting = t.waiting) : s = t := by
  cases s; cases t; simp_all [childView]
  exact ⟨funext fun k => (call k).1, funext fun k => (call k).2⟩

def journalSystemProjection (b : JournalScope) (initial : {h // b.ready h}) :
    Smh.Refinement (scopedHost b initial) (system (b.view initial.val)) where
  state h := b.view h.val
  event e := some e.val
  init := rfl
  step h e := by
    apply systemState_ext _ (waiting_step b h.val e.val)
    intro k
    by_cases tracked : k ∈ b.keys
    · exact observed_call (at_step b _ _ k tracked (h.property k tracked) _ e.property) tracked
    · rw [outside_view b h.val k tracked e.val e.property]
      simp [childView,JournalScope.view,tracked]

private theorem scoped_run (b : JournalScope) (initial h : {h // b.ready h})
    (es : List {e // b.allowed e}) :
    ((scopedHost b initial).runFrom h es).val =
      hostJournal.runFrom h.val (es.map fun e => b.route e.val) := by
  induction es generalizing h with
  | nil => rfl
  | cons e es ih => exact ih ((scopedHost b initial).step h e)

/-- Direct statement about actual hostJournal traces, starting after registration. -/
theorem journal_projects_to_system (b : JournalScope) (h : JournalHost) (ready : b.ready h)
    (es : List {e // b.allowed e}) :
    b.view (hostJournal.runFrom h (es.map fun e => b.route e.val)) =
      (system (b.view h)).run (es.map Subtype.val) := by
  let initial : {h // b.ready h} := ⟨h,ready⟩
  rw [← scoped_run b initial initial es]
  simpa [journalSystemProjection, Smh.Machine.run, scopedHost, initial, List.filterMap_eq_map] using
    (journalSystemProjection b initial).run es

def journalQueues (b : JournalScope) (initial : {h // b.ready h}) :
    Smh.Refinement (scopedHost b initial)
      (inboxClaims (b.view initial.val).waiting.1 (b.view initial.val).waiting.2) :=
  (journalSystemProjection b initial).trans {
    state := SystemState.waiting
    event := fun | .claim t => some t | _ => none
    init := rfl
    step := by intro s e; cases e <;> rfl }

def journalApprovals (b : JournalScope) (initial : {h // b.ready h})
    (pending : (b.view initial.val).decisions = approvals.init) :
    Smh.Refinement (scopedHost b initial) approvals :=
  (journalSystemProjection b initial).trans {
    state := SystemState.decisions
    event := fun | .answer e => some e | .stop k => some ⟨k,.cancelled,[]⟩ | _ => none
    init := pending
    step := by intro s e; cases e <;> rfl }

end Model
