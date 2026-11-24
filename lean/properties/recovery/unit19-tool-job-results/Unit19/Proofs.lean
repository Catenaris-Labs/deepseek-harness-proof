import Unit19.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit19

attribute [local simp] Model.putAt

theorem update_preserves_other_identity (items : String → α) (key other : String) (value : α)
    (apart : other ≠ key) : updateAt items key value other = items other := by
  simp [updateAt, apart]

theorem distinct_completions_commute (items : String → α) (a b : String) (x y : α)
    (apart : a ≠ b) :
    updateAt (updateAt items a x) b y = updateAt (updateAt items b y) a x := by
  funext id
  by_cases first : id = a <;> by_cases second : id = b <;> simp_all [updateAt]

theorem unfinished_head_blocks_later_results (ready : Ready) (id : Model.ToolCallId) (rest : List Model.ToolCallId)
    (missing : ready id = none) : commit ready (id :: rest) = [] := by
  simp [commit, missing]

theorem each_result_uses_its_own_slot (ready : Ready) (ids : List Model.ToolCallId) (result : BatchResult)
    (present : result ∈ commit ready ids) : ready result.id = some result.payload := by
  induction ids with
  | nil => simp [commit] at present
  | cons id rest ih =>
    cases h : ready id with
    | none => simp [commit, h] at present
    | some value =>
      simp only [commit, h, List.mem_cons] at present
      rcases present with rfl | later
      · exact h
      · exact ih later

theorem committed_ids_are_a_prefix (ready : Ready) (ids : List Model.ToolCallId) :
    ∃ suffix, (commit ready ids).map BatchResult.id ++ suffix = ids := by
  induction ids with
  | nil => exact ⟨[], rfl⟩
  | cons id rest ih =>
    cases h : ready id with
    | none => exact ⟨id :: rest, by simp [commit, h]⟩
    | some value =>
      obtain ⟨suffix, eq⟩ := ih
      exact ⟨suffix, by simp [commit, h, eq]⟩

theorem all_completed_results_follow_submission_order (ready : Ready) (ids : List Model.ToolCallId)
    (done : ∀ id ∈ ids, (ready id).isSome = true) :
    (commit ready ids).map BatchResult.id = ids := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    have head := done id (by simp)
    have tail := ih fun key mem => done key (by simp [mem])
    cases h : ready id <;> simp_all [commit]

theorem job_settlement_is_keyed (jobs : Registry) (id other : Model.JobId) (status : JobPhase)
    (apart : other ≠ id) : finishJob jobs id status other = jobs other := by
  unfold finishJob
  split <;> simp [updateAt, apart]

theorem terminal_job_cannot_change_status (jobs : Registry) (id : Model.JobId) (status : JobPhase)
    (terminal : (jobs id).status ≠ .running) : finishJob jobs id status = jobs := by
  simp [finishJob, terminal]

theorem terminal_job_cannot_append_output (jobs : Registry) (id : Model.JobId) (text : String)
    (terminal : (jobs id).status ≠ .running) : writeJob jobs id text = jobs := by
  simp [writeJob, terminal]

theorem output_is_keyed (jobs : Registry) (id other : Model.JobId) (text : String)
    (apart : other ≠ id) : writeJob jobs id text other = jobs other := by
  unfold writeJob
  split <;> simp [updateAt, apart]

theorem observing_does_not_advance_model_cursor (jobs : Registry) (id : Model.JobId) :
    consume (view jobs id).2 id = consume jobs id := by rfl

theorem consuming_one_job_preserves_other_jobs (jobs : Registry) (id other : Model.JobId)
    (apart : other ≠ id) : (consume jobs id).2 other = jobs other := by
  simp [consume, updateAt, apart]

theorem second_read_without_new_output_is_empty (jobs : Registry) (id : Model.JobId) :
    (consume (consume jobs id).2 id).1 = [] := by
  simp [consume, updateAt]

theorem later_read_returns_only_the_new_suffix (jobs : Registry) (id : Model.JobId) (text : String)
    (running : (jobs id).status = .running) :
    (consume (writeJob (consume jobs id).2 id text) id).1 = Model.jobChunk text := by
  simp [consume, writeJob, updateAt, running]

def jobFeedRefinement (k : Model.JobId) (jobs : Registry) : Smh.Refinement
    (⟨jobs,jobStep⟩ : Smh.Machine Registry _) (Model.followBuffer (observedBuffer k jobs)) where
  state := observedBuffer k
  event e := if e.1 = k then match e.2 with
    | .append x => some (.append x)
    | .settle .running | .read => none
    | .settle _ => some .finish
    else none
  init := rfl
  step s e := by
    obtain ⟨id,op⟩ := e
    by_cases same : id = k
    · subst id
      cases op with
      | append x | read => cases h : (s k).status <;>
          simp [jobStep, writeJob, consume, observedBuffer, updateAt, Model.followBuffer, h]
      | settle p => cases p <;> cases h : (s k).status <;>
          simp [jobStep, finishJob, observedBuffer, updateAt, Model.followBuffer, h]
    · cases op <;> simp [jobStep, writeJob, finishJob, consume, observedBuffer, same, updateAt, Ne.symm same]
      all_goals split <;> simp_all [Ne.symm same]

def sessionJobBuffer (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement
    (Model.sessionProtocol (Model.startSessionJob k job) (fun e : Model.FollowOp => match e with
      | .crash => .restart | op => .signal k (.job job op)))
    (Model.followBuffer (some (true,[]))) :=
  Model.jobBufferProjection k job

theorem sessionJobBufferMixed (k : Model.CardOccurrence) (job : Model.JobId) :
    (Model.surfaceSlice k).Tracks ((sessionJobBuffer k job).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionJobBufferExecution (k : Model.CardOccurrence) (job : Model.JobId) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionJobBuffer k job) (Model.jobBufferDecoder k job)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionJobBuffer k job) (sessionJobBufferMixed k job) (Model.jobBufferDecoder k job)

theorem jobFeedRefinementInHost (k : Model.JobId) (jobs : Registry) :
    Model.HostSubstitution (jobFeedRefinement k jobs) :=
  Model.substituteInHost _

theorem sessionJobBufferInHost (k : Model.CardOccurrence) (job : Model.JobId) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionJobBufferExecution k job)) :=
  Model.replayInHost _

end Unit19
