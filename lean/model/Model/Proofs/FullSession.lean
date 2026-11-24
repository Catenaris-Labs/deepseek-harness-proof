import Model.FullSession
import Model.SessionInterleavings
import Model.Proofs.SessionInterleavings
import Model.SessionObservations
import Model.Proofs.SessionObservations

namespace Model

theorem admission_reads_directory (s : SessionState) (k : CardOccurrence) (op : SurfaceOp) :
    acceptsSignal (directory s).inputs k op = acceptsSignal s k op := by cases op <;> rfl

private theorem policy_preserved (s : CallSurface) (op : SurfaceOp) :
    (surfaceStep s op).policy = s.policy := by
  cases op <;> try rfl
  simp [surfaceStep]; split <;> simp

theorem directory_step (s : SessionState) (e : SessionOp) :
    directory (sessionStep s e) = directoryStep (directory s) e := by
  cases e <;> try rfl
  case signal k op =>
    apply CallDirectory.ext
    · rfl
    · cases op <;> rfl
    · funext j
      change (putAt s.surfaces k (applySignal s k op) j).policy.issuingPeer = _
      by_cases h : j = k
      · subst j
        simp only [putAt,↓reduceIte]
        change (applySignal s k op).policy.issuingPeer = (s.surfaces k).policy.issuingPeer
        unfold applySignal
        split
        · rw [policy_preserved]
        · rfl
      · simp [putAt,h,directoryStep,directory]
  case stop k =>
    apply CallDirectory.ext <;> try rfl
    funext j
    by_cases h : j = k <;> simp [sessionStep,directory,directoryStep,putAt,h,closeSurface,updateRun]
  case batch t n cs =>
    by_cases ok : (cs.map Prod.fst).Nodup <;>
      simp [sessionStep,admitSessionBatch,directory,directoryStep,runBookStep,decisionStep,ok]
  case spawn p n t i h => cases hr : s.runs p <;> simp [sessionStep,directory,directoryStep,runBookStep,decisionStep,hr,insertRun]
  case ask => simp [sessionStep,directory,directoryStep,runBookStep,decisionStep]; split <;> simp
  case submit => simp [sessionStep,directory,directoryStep,runBookStep,decisionStep]; split <;> simp

def directoryProjection : Smh.Refinement sessionMachine (⟨{},directoryStep⟩ : Smh.Machine CallDirectory SessionOp) where
  state := directory
  event := some
  init := rfl
  step := directory_step

theorem surface_at_step (s : SessionState) (k : CardOccurrence) (e : SessionOp) :
    (sessionStep s e).surfaces k = advanceSurface (s.surfaces k) (surfaceChange (directory s) k e) := by
  cases e <;> try rfl
  case signal j op =>
    by_cases same : k = j
    · subst j
      cases ok : acceptsSignal s k op <;> simp only [sessionStep,putAt,surfaceChange,applySignal,
        admission_reads_directory,ok,decide_true,Bool.true_and,advanceSurface,↓reduceIte] <;> rfl
    · simp [sessionStep,putAt,surfaceChange,same,advanceSurface]
  case stop j => by_cases same : k = j <;> simp [sessionStep,putAt,surfaceChange,advanceSurface,same]
  all_goals simp [sessionStep,admitSessionBatch,insertRun,surfaceChange,advanceSurface] <;> split <;> rfl

/-- Guard scans are insensitive to even same-occurrence sibling signals, stops
    and restarts. A full trace needs only the denial bits for this occurrence. -/
def guardHistory (k : CardOccurrence) : Smh.Refinement sessionMachine (historyFeed (α := Bool) []) where
  state s := (s.surfaces k).guards
  event := guardInput k
  init := rfl
  step s e := by
    change ((sessionStep s e).surfaces k).guards = _
    rw [surface_at_step]
    cases e <;> try rfl
    case stop j => by_cases eq : k = j <;> simp [surfaceChange,advanceSurface,guardInput,closeSurface,eq]
    case signal j op =>
      by_cases eq : k = j
      · subst j
        cases ok : acceptsSignal (directory s).inputs k op
        · simp only [surfaceChange,decide_true,Bool.true_and,ok,Bool.false_eq_true,ite_false,advanceSurface]
          cases op <;> first | rfl | contradiction
        · simp only [surfaceChange,decide_true,Bool.true_and,ok,ite_true,advanceSurface]
          cases op <;> simp [guardInput,historyFeed,surfaceStep] <;> split <;> rfl
      · cases op <;> simp [surfaceChange,advanceSurface,guardInput,eq]

def occurrenceProjection (k : CardOccurrence) : Smh.Refinement sessionMachine (surfaceMachine k) where
  state s := (directory s,s.surfaces k)
  event := some
  init := rfl
  step s e := Prod.ext (directory_step s e) (surface_at_step s k e)

def inboxProjection : Smh.Refinement sessionMachine (⟨[],promptStep⟩ : Smh.Machine (List PromptRow) SessionOp) where
  state := SessionState.prompts
  event := some
  init := rfl
  step s e := by cases e <;> try rfl
                 all_goals simp [sessionMachine,sessionStep,promptStep,admitSessionBatch,insertRun] <;> split <;> rfl

/-- Neither claiming nor crash recovery changes the set of admitted request IDs. -/
private theorem claimIds (rows : List PromptRow) (turn : Bool) :
    (claimRows turn rows).map (fun r => r.identity.requestId) = rows.map (fun r => r.identity.requestId) := by
  induction rows generalizing turn with
  | nil => rfl
  | cons r rs ih =>
    simp only [claimRows]
    repeat' first | split | simp [ih]

private theorem steerReceipts (rows : List PromptRow) (id : MessageId) (part : SteerPart)
    (req : PromptRequestId) :
    (steerRows id part rows).any (fun r => r.identity.requestId == req) =
      rows.any (fun r => r.identity.requestId == req) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases same : r.identity.messageId = id
    · cases part with
      | removeCanceled =>
        cases ht : r.atStep <;> cases hp : r.place <;> simp [steerRows,same,ht,hp]
      | insertNextStep =>
        by_cases pending : r.place = .steering <;> simp [steerRows,same,pending,Bool.or_comm]
    · simp [steerRows,same,ih]

def receiptFor (id : PromptRequestId) : Smh.Refinement sessionMachine receiptIndex :=
  inboxProjection.trans {
    state := fun rows => rows.any fun r => r.identity.requestId == id
    event := fun | .submit p _ => some (p.requestId == id) | _ => none
    init := rfl
    step := by
      intro rows e
      cases e <;> try rfl
      case steer message part => exact steerReceipts rows message part id
      case claim turn =>
        change (claimRows turn rows).any _ = rows.any _
        have h := congrArg (List.any · (· == id)) (claimIds rows turn)
        simpa [List.any_map,Function.comp_def] using h
      case submit p t =>
        simp [promptStep,receiptIndex]
        split <;> simp_all <;> grind
      case recordUser p =>
        simp [promptStep,List.any_map,Function.comp_def]
        apply List.any_congr <;> first | rfl | (intros; split <;> rfl)
      case restart => simp [promptStep,List.any_map,Function.comp_def]
  }

def logProjection : Smh.Refinement sessionMachine (⟨([],[]),logStep⟩ : Smh.Machine _ SessionOp) where
  state s := (s.history,s.outstanding)
  event := some
  init := rfl
  step s e := by cases e <;> try rfl
                 case batch t n cs => by_cases h : (cs.map Prod.fst).Nodup <;> simp [sessionMachine,sessionStep,logStep,admitSessionBatch,h]
                 all_goals simp [sessionMachine,sessionStep,logStep,insertRun] <;> split <;> simp

def serviceProjection : Smh.Refinement sessionMachine (⟨({},{}),domainServices⟩ : Smh.Machine _ SessionOp) where
  state s := (directory s,s.services)
  event := some
  init := rfl
  step s e := Prod.ext (directory_step s e) (by
    change (sessionStep s e).services = (domainServices (directory s,s.services) e).2
    rw [session_services_step]; cases e <;> rfl)

def transferProjection : Smh.Refinement sessionMachine (⟨{},transferStep⟩ : Smh.Machine _ SessionOp) where
  state := SessionState.file
  event := some
  init := rfl
  step s e := by cases e <;> try rfl
                 all_goals simp [sessionMachine,sessionStep,transferStep,admitSessionBatch,insertRun] <;> split <;> rfl

def surfaceSlice (k : CardOccurrence) : SessionSlice (CallDirectory × CallSurface) :=
  ⟨_,occurrenceProjection k,fun _ => rfl,fun (d,v) => {d.inputs with surfaces := fun _ => v}⟩

def servicesSlice : SessionSlice (CallDirectory × Services) :=
  ⟨_,serviceProjection,fun _ => rfl,fun (d,v) => {d.inputs with services := v}⟩

def directorySlice : SessionSlice CallDirectory :=
  ⟨_,directoryProjection,fun _ => rfl,CallDirectory.inputs⟩

def promptsSlice : SessionSlice (List PromptRow) :=
  ⟨_,inboxProjection,fun _ => rfl,fun rows => {prompts := rows}⟩

def logSlice : SessionSlice (List CallLogAction × List CardOccurrence) :=
  ⟨_,logProjection,fun _ => rfl,fun (hist,pending) => {history := hist,outstanding := pending}⟩

def transferSlice : SessionSlice TransferState :=
  ⟨_,transferProjection,fun _ => rfl,fun st => {file := st}⟩

/-- Covers *every prefix* by universal quantification over initial state and
    arbitrary finite event list, including the empty list. -/
def SessionSlice.Tracks (v : SessionSlice σ) (read : SessionState → α) : Prop :=
  ∀ s es, read (sessionMachine.runFrom s es) =
    read (v.representative (v.machine.runFrom (v.projection.state s) es))

theorem SessionSlice.tracks (v : SessionSlice σ) (read : SessionState → α)
    (locality : ∀ s, read (v.representative (v.projection.state s)) = read s) : v.Tracks read := by
  intro s es
  rw [← locality (sessionMachine.runFrom s es),v.projection.runFrom]
  have h : es.filterMap v.projection.event = es := by
    have f : v.projection.event = some := funext v.allEvents
    simp [f]
  rw [h]

/-- Identical retained state suffices for identical future reads, even if
    discarded fields differ and an arbitrary suffix drives both sessions. -/
theorem SessionSlice.independent (v : SessionSlice σ) {read : SessionState → α} (tr : v.Tracks read) (s t : SessionState)
    (equal : v.projection.state s = v.projection.state t) (es : List SessionOp) :
    read (sessionMachine.runFrom s es) = read (sessionMachine.runFrom t es) := by rw [tr s,tr t,equal]

theorem SessionSlice.routed (v : SessionSlice σ) {read : SessionState → α} (tr : v.Tracks read)
    (sid : SessionId) (host : SessionId → SessionState) (es : List RoutedOp) :
    read ((hostJournal.runFrom host es) sid) =
      read (v.representative (v.machine.runFrom (v.projection.state (host sid))
        (es.filterMap (journalProjection sid).event))) := by
  have eqn := (journalProjection sid).runFrom es host
  change (hostJournal.runFrom host es) sid = _ at eqn
  rw [eqn]; exact tr _ _

/-- Predict a block of unit inputs after an arbitrary interleaved prefix.
    The suffix is executed by the unit's own transition, initialized only
    from the reduced machine. Choose any prefix to check a block anywhere. -/
theorem SessionSlice.protocolAfterPrefix (v : SessionSlice σ) {m : Smh.Machine α δ}
    {init : SessionState} {encode : ε → SessionOp}
    (r : Smh.Refinement (sessionProtocol init encode) m) (tr : v.Tracks r.state)
    (s : SessionState) (history : List SessionOp) (inputs : List ε) :
    r.state (sessionMachine.runFrom s (history ++ inputs.map encode)) =
      m.runFrom (r.state (v.representative (v.machine.runFrom (v.projection.state s) history)))
        (inputs.filterMap r.event) := by
  simp only [Smh.Machine.runFrom,List.foldl_append,List.foldl_map]
  exact (r.runFrom inputs (sessionMachine.runFrom s history)).trans
    (congrArg (fun st => m.runFrom st (inputs.filterMap r.event)) (tr s history))

/-- A live-only unit cannot be resumed after retirement. If the arbitrary
    prefix ends live, its independent reducer predicts the entire next block. -/
theorem SessionSlice.liveAfterPrefix (v : SessionSlice σ) {m : Smh.Machine α δ}
    {k : CardOccurrence} {p : CallPolicy} {encode : ε → SurfaceOp}
    (r : Smh.Refinement (inFlightProtocol k p encode) m) (tr : v.Tracks (whenLive k r.state))
    (s : SessionState) (history : List SessionOp) (inputs : List ε)
    (live : liveOccurrence (sessionMachine.runFrom s history) k = true) :
    let start := (⟨sessionMachine.runFrom s history,live⟩ : {st // liveOccurrence st k = true})
    some (r.state ((inFlightProtocol k p encode).runFrom start inputs)) =
      (whenLive k r.state (v.representative (v.machine.runFrom (v.projection.state s) history))).map
        (fun st => m.runFrom st (inputs.filterMap r.event)) := by
  dsimp only
  rw [← tr s history]
  simp only [whenLive,live,↓reduceDIte,Option.map_some,r.runFrom]

theorem no_live_text (s : SessionState) (k : CardOccurrence) (x : String)
    (closed : liveOccurrence s k = false) : sessionStep s (.signal k (.text x)) = s :=
  rejected_signal_stutters s k _ closed

theorem live_text_step (s : SessionState) (k : CardOccurrence) (x : String)
    (live : liveOccurrence s k = true) :
    ((sessionStep s (.signal k (.text x))).surfaces k).output =
      liveOutput.step (s.surfaces k).output (.write x) := by
  simp [sessionStep,putAt,live,surfaceStep]

/-- The job owns its output. Stopping its initiating call preserves a
    previously registered buffer; cold restart drops the in-memory producer. -/
theorem detached_job_after_stop (s : SessionState) (k : CardOccurrence) (id : JobId) (x : String) :
    let stopped := sessionStep s (.stop k)
    ((sessionStep stopped (.signal k (.job id (.append x)))).surfaces k).jobs id =
      (followBuffer none).step ((s.surfaces k).jobs id) (.append x) ∧
    ((sessionStep (sessionStep stopped .restart) (.signal k (.job id (.append x)))).surfaces k).jobs id = none := by
  simp [sessionStep,putAt,surfaceStep,closeSurface,restartSurface,followBuffer]

/-- A published job keeps its prior output and accepts the next nonempty chunk
    even after the launching invocation was stopped. -/
theorem job_outlives_stop (s : SessionState) (k : CardOccurrence) (id : JobId)
    (prior : List String) (x : String) (running : (s.surfaces k).jobs id = some (true,prior))
    (chunk : x ≠ "") :
    ((sessionMachine.runFrom s [.stop k,.signal k (.job id (.append x))]).surfaces k).jobs id =
      some (true,prior ++ [x]) := by
  simpa [Smh.Machine.runFrom,sessionMachine,running,followBuffer,jobChunk,chunk] using
    (detached_job_after_stop s k id x).1

theorem detached_append_iff_running (st : Option (Bool × List String)) (x : String) :
    (followBuffer none).step st (.append x) ≠ st ↔ x ≠ "" ∧ ∃ xs, st = some (true,xs) := by
  cases st with
  | none => simp [followBuffer]
  | some p => obtain ⟨live,xs⟩ := p; cases live <;> by_cases empty : x = "" <;> simp [followBuffer,jobChunk,empty]

/-- A PTC timer belongs to a live invocation. An early deadline cannot close
    the callback channel of a declaration that has not happened yet. -/
theorem inactive_deadline_stutters (s : SessionState) (k : CardOccurrence)
    (inactive : liveOccurrence s k = false) : sessionStep s (.signal k .deadline) = s :=
  rejected_signal_stutters s k _ inactive

theorem first_callback_ignores_early_deadline (k : CardOccurrence) (head : CallHead) (label : String) :
    ((sessionMachine.run [.signal k .deadline,.declare k head,.signal k (.callback label)]).surfaces k).callbacks =
      (true,[label]) := by
  simp [Smh.Machine.run,Smh.Machine.runFrom,sessionMachine,sessionStep,liveOccurrence,
    insertRun,surfaceStep,putAt,liveOutput]

/-- Addressing an absent slot directly cannot create a text buffer. -/
theorem undeclared_text_stutters (s : SessionState) (k : CardOccurrence) (x : String)
    (missing : s.runs k = none) : sessionStep s (.signal k (.text x)) = s :=
  no_live_text _ _ _ (by simp [liveOccurrence,missing])

theorem text_after_retirement (h : SessionId → SessionState) (sid : SessionId)
    (k : CardOccurrence) (r : RunSlot) (present : (h sid).runs k = some r)
    (suffix : List RoutedOp) (text : String) :
    let s := (hostJournal.runFrom h (⟨sid,.stop k⟩ :: suffix)) sid
    sessionStep s (.signal k (.text text)) = s := by
  have stopped : ClosedOccurrence ((hostJournal.step h ⟨sid,.stop k⟩) sid) k := by
    simpa [hostJournal,putAt] using stopped_declared_slot (h sid) k r present
  obtain ⟨slot,seen,closed⟩ := closed_after_suffix _ sid k stopped suffix
  change ((hostJournal.runFrom h (⟨sid,.stop k⟩ :: suffix)) sid).runs k = some slot at seen
  apply no_live_text
  simp [liveOccurrence,seen,closed,beq_iff_eq]

/-- Job events have a separate admission boundary. Even if the outer signal
    arrives, an unknown or settled producer cannot change its own buffer. -/
theorem append_changes_buffer_iff (s : SessionState) (k : CardOccurrence) (job : JobId) (text : String) :
    ((sessionStep s (.signal k (.job job (.append text)))).surfaces k).jobs job ≠ (s.surfaces k).jobs job ↔
      text ≠ "" ∧ ∃ prior, (s.surfaces k).jobs job = some (true,prior) := by
  simpa only [sessionStep,putAt,applySignal,acceptsSignal,↓reduceIte,surfaceStep] using
    detached_append_iff_running ((s.surfaces k).jobs job) text

/-- Client history, producer output and other surface signals cannot create a
    call, launch a runner, open a transfer, or add a durable inbox/history row.
    The authenticated peer reply may settle an ask, so approvals are excluded. -/
theorem signal_trace_preserves_effects (s : SessionState) (signals : List (CardOccurrence × SurfaceOp)) :
    let final := sessionMachine.runFrom s (signals.map (fun (k,op) => .signal k op))
    final.runs = s.runs ∧ final.services = s.services ∧ final.file = s.file ∧
      final.prompts = s.prompts ∧ final.history = s.history ∧ final.outstanding = s.outstanding := by
  induction signals generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons pair rest ih =>
    obtain ⟨k,op⟩ := pair
    exact ih (sessionStep s (.signal k op))

end Model
