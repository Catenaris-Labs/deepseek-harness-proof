import Model.Session

namespace Model

/-- In addition to the decision, retain the stopped card's result and rule out
    a successful parent notification. New calls can use the same public ID. -/
def RetiredCall (s : SessionState) (k : CardOccurrence) (id : ApprovalId) : Prop :=
  s.asks id = some ⟨k,some .cancelled⟩ ∧ ∃ r, s.runs k = some r ∧
    r.result = some .cancelled ∧ (r.phase = .stopping ∨ r.phase = .aborted)

private theorem batch_keeps_slot (m : CardOccurrence → Option RunSlot) (k : CardOccurrence)
    (r : RunSlot) (present : m k = some r) (calls : List (ToolCallId × CallHead)) (t n : Nat) :
    calls.foldl (addBatchSlot t n) m k = some r := by
  induction calls generalizing m with
  | nil => exact present
  | cons c cs ih =>
    apply ih
    by_cases same : k = ⟨t,n,c.1⟩ <;> simp_all [addBatchSlot,putAt]

private theorem retired_step (s : SessionState) (k : CardOccurrence) (id : ApprovalId)
    (retired : RetiredCall s k id) (e : SessionOp) : RetiredCall (sessionStep s e) k id := by
  obtain ⟨ask,r,run,result,phase⟩ := retired
  have keep (s' : SessionState) (a : s'.asks id = s.asks id) (v : s'.runs k = some r) :
      RetiredCall s' k id := ⟨a.trans ask,r,v,result,phase⟩
  cases e with
  | batch t n cs =>
    simp only [sessionStep, admitSessionBatch]
    split
    · exact keep _ rfl run
    · exact keep _ rfl (batch_keeps_slot _ _ _ run cs t n)
  | declare j h =>
    refine keep _ ?_ ?_
    · rfl
    by_cases eq : k = j <;> simp_all [sessionStep,insertRun,putAt]
  | spawn p n t step h =>
    simp only [sessionStep]
    split
    · exact keep _ rfl run
    · refine keep _ ?_ ?_
      · rfl
      by_cases eq : k = childOccurrence p n t step <;> simp_all [insertRun,putAt]
  | steer | commandWrite | service | dispatch => exact keep _ rfl run
  | signal j op =>
    refine keep _ ?_ run
    cases op <;> try rfl
    rename_i peer a owner answer
    by_cases eq : id = a
    · subst a; simp [sessionStep,eligiblePeer,ask]
    · simp only [sessionStep,decidePeer]; split <;> simp [putAt,eq]
  | ask j a =>
    simp only [sessionStep]
    split
    · refine keep _ ?_ ?_
      · by_cases eq : id = a <;> simp_all [putAt]
      · exact run
    · exact keep _ rfl run
  | answer a d =>
    refine keep _ ?_ ?_
    · by_cases eq : id = a <;> simp_all [sessionStep,putAt]
    · exact run
  | stop j =>
    have settled : (sessionStep s (.stop j)).asks id = some ⟨k,some .cancelled⟩ := by
      by_cases eq : k = j <;> simp [sessionStep,ask,closeApproval,eq]
    refine ⟨settled,?_⟩
    by_cases eq : k = j
    · subst j
      refine ⟨r.stop,by simp [sessionStep,updateRun,putAt,run],?_⟩
      rcases phase with hp | hp <;> simp [RunSlot.stop,hp,result]
    · exact ⟨r,by simp [sessionStep,updateRun,putAt,eq,run],result,phase⟩
  | start j h =>
    refine keep _ ?_ ?_
    · rfl
    by_cases eq : k = j <;> simp_all [sessionStep,updateRun,putAt]
  | result j failed values =>
    refine keep _ ?_ ?_
    · rfl
    by_cases eq : k = j <;> simp_all [sessionStep,updateRun,putAt]
    cases r; simp_all
  | finish j v =>
    refine ⟨ask,?_⟩
    by_cases eq : k = j
    · subst j
      refine ⟨{r with phase := finishChild v r.phase},by simp [sessionStep,updateRun,putAt,run], result,?_⟩
      rcases phase with hp | hp <;> simp [finishChild,hp]
    · exact ⟨r,by simp [sessionStep,updateRun,putAt,eq,run],result,phase⟩
  | submit => simp only [sessionStep]; split <;> exact keep _ rfl run
  | claim | recordUser | fileEvent => exact keep _ rfl run
  | restart =>
    refine ⟨by simp [sessionStep,ask,closeApproval],r.close,by simp [sessionStep,run],?_⟩
    rcases phase with hp | hp <;> simp [RunSlot.close,result,hp]

theorem stopped_occurrence_survives_reuse (h : SessionId → SessionState) (sid : SessionId)
    (k : CardOccurrence) (id : ApprovalId) (r : RunSlot)
    (pending : (h sid).asks id = some ⟨k,none⟩) (active : (h sid).runs k = some r)
    (running : r.phase = .running) (waiting : r.result = none) (suffix : List RoutedOp) :
    RetiredCall ((hostJournal.runFrom h (⟨sid,.stop k⟩ :: suffix)) sid) k id := by
  have closed : RetiredCall ((hostJournal.step h ⟨sid,.stop k⟩) sid) k id := by
    refine ⟨?_,r.stop,?_,?_⟩ <;> simp [hostJournal,putAt,sessionStep,updateRun,pending,
      active,closeApproval,RunSlot.stop,running,waiting]
  suffices allSteps : ∀ (host : SessionId → SessionState), RetiredCall (host sid) k id →
      RetiredCall ((hostJournal.runFrom host suffix) sid) k id from
    allSteps _ closed
  induction suffix with
  | nil => exact fun _ hr => hr
  | cons e es ih =>
    intro host hr
    apply ih (hostJournal.step host e)
    by_cases eq : sid = e.session
    · subst sid
      simpa [hostJournal,putAt] using retired_step _ _ _ hr e.op
    · simpa [hostJournal,putAt,eq] using hr

theorem RetiredCall.parent_notice {id : ApprovalId} (retired : RetiredCall s k id) (sender : SessionId) :
    let notice := (s.runs k).bind fun row => childNotice sender row.phase
    notice = none ∨ notice = some ⟨sender,"aborted",[]⟩ := by
  obtain ⟨_,r,seen,_,hp | hp⟩ := retired <;> simp [seen,hp,childNotice]


/-- A declared occurrence never re-enters running after it has stopped. This
    invariant does not require an approval request to have existed. -/
def ClosedOccurrence (s : SessionState) (k : CardOccurrence) :=
  ∃ r, s.runs k = some r ∧ r.phase ≠ .running

theorem ClosedOccurrence.step (closed : ClosedOccurrence s k) (e : SessionOp) :
    ClosedOccurrence (sessionStep s e) k := by
  obtain ⟨r,seen,phase⟩ := closed
  have keep (next : SessionState) (same : next.runs k = some r) :
      ClosedOccurrence next k := ⟨r,same,phase⟩
  cases e with
  | batch t n cs =>
    simp only [sessionStep,admitSessionBatch]; split
    · exact keep _ seen
    · exact keep _ (batch_keeps_slot _ _ _ seen cs t n)
  | declare j h =>
    apply keep; by_cases eq : k = j <;> simp_all [sessionStep,insertRun,putAt]
  | spawn p n t step h =>
    simp only [sessionStep]; split
    · exact keep _ seen
    · apply keep; by_cases eq : k = childOccurrence p n t step <;> simp_all [insertRun,putAt]
  | ask | submit => simp only [sessionStep]; split <;> exact keep _ seen
  | stop j =>
    by_cases eq : k = j
    · subst j; refine ⟨r.stop,by simp [sessionStep,updateRun,putAt,seen],?_⟩
      cases hp : r.phase <;> simp_all [RunSlot.stop]
    · exact keep _ (by simp [sessionStep,updateRun,putAt,eq,seen])
  | finish j v =>
    by_cases eq : k = j
    · subst j; refine ⟨{r with phase := finishChild v r.phase},by simp [sessionStep,updateRun,putAt,seen],?_⟩
      cases hp : r.phase <;> simp_all [finishChild]
    · exact keep _ (by simp [sessionStep,updateRun,putAt,eq,seen])
  | start j h =>
    apply keep; by_cases eq : k = j <;> simp_all [sessionStep,updateRun,putAt]
  | result j f vs =>
    by_cases eq : k = j
    · subst j; exact ⟨{r with result := r.result.or (some (.returned f vs))},by simp [sessionStep,updateRun,putAt,seen],phase⟩
    · exact keep _ (by simp [sessionStep,updateRun,putAt,eq,seen])
  | restart =>
    exact ⟨r.close,by simp [sessionStep,seen],by cases hp : r.phase <;> simp [RunSlot.close,hp]⟩
  | _ => exact keep _ seen

theorem closed_after_suffix (h : SessionId → SessionState) (sid : SessionId) (k : CardOccurrence)
    (closed : ClosedOccurrence (h sid) k) (events : List RoutedOp) :
    ClosedOccurrence ((hostJournal.runFrom h events) sid) k := by
  induction events generalizing h with
  | nil => exact closed
  | cons e es ih =>
    apply ih (hostJournal.step h e)
    by_cases eq : sid = e.session
    · simpa [hostJournal,putAt,eq] using closed.step e.op
    · simpa [hostJournal,putAt,eq] using closed

theorem stopped_declared_slot (s : SessionState) (k : CardOccurrence) (r : RunSlot)
    (seen : s.runs k = some r) : ClosedOccurrence (sessionStep s (.stop k)) k := by
  refine ⟨r.stop,by simp [sessionStep,updateRun,putAt,seen],?_⟩
  cases hp : r.phase <;> simp [RunSlot.stop,hp]

end Model
