import Unit19.Proofs

/-! The rules of `spec/recovery/unit19-tool-job-results.md` as theorems about the model.

`commit` writes a batch's ready results in submission order; `updateAt` settles one
sub-call; `finishJob`, `writeJob`, `view` and `consume` act on the job registry. The
original `2e39e70` and the fork `254a15c` agree on this unit: its comparison shows no
difference and no judge rejection on either. -/

open Lean

namespace Unit19.Spec

/-- P1: native results are written in the model's order, each from its own call's slot; an
unfinished earlier call holds the later ones back. -/
theorem p1_order (ready : Ready) (ids : List Model.ToolCallId) (done : ∀ id ∈ ids, (ready id).isSome = true) :
    (commit ready ids).map BatchResult.id = ids := all_completed_results_follow_submission_order ready ids done

theorem p1_identity (ready : Ready) (ids : List Model.ToolCallId) (result : BatchResult) (present : result ∈ commit ready ids) :
    ready result.id = some result.payload := each_result_uses_its_own_slot ready ids result present

theorem p1_prefix (ready : Ready) (id : Model.ToolCallId) (rest ids : List Model.ToolCallId) (missing : ready id = none) :
    commit ready (id :: rest) = [] ∧ ∃ suffix, (commit ready ids).map BatchResult.id ++ suffix = ids :=
  ⟨unfinished_head_blocks_later_results ready id rest missing, committed_ids_are_a_prefix ready ids⟩

/-- P2: PTC sub-calls settle in their own slots, in any completion order. -/
theorem p2_subcalls {α : Type} (items : String → α) (a b : String) (x y : α) (apart : a ≠ b) :
    updateAt (updateAt items a x) b y = updateAt (updateAt items b y) a x ∧ updateAt items a x b = items b :=
  ⟨distinct_completions_commute items a b x y apart, update_preserves_other_identity items a b x (Ne.symm apart)⟩

/-- J1: a job settles by its own ID, once; a terminal job neither changes status nor takes
output. -/
theorem j1_settle (jobs : Registry) (id other : Model.JobId) (status : JobPhase) (text : String) (apart : other ≠ id) :
    finishJob jobs id status other = jobs other ∧
      ((jobs id).status ≠ .running → finishJob jobs id status = jobs ∧ writeJob jobs id text = jobs) :=
  ⟨job_settlement_is_keyed jobs id other status apart, fun t =>
    ⟨terminal_job_cannot_change_status jobs id status t, terminal_job_cannot_append_output jobs id text t⟩⟩

/-- J2: output is keyed by job; observing does not move the model's cursor; a read returns
only new output, and leaves other jobs alone. -/
theorem j2_cursor (jobs : Registry) (id other : Model.JobId) (text : String) (apart : other ≠ id) :
    writeJob jobs id text other = jobs other ∧ consume (view jobs id).2 id = consume jobs id ∧
      (consume jobs id).2 other = jobs other ∧ (consume (consume jobs id).2 id).1 = [] :=
  ⟨output_is_keyed jobs id other text apart, observing_does_not_advance_model_cursor jobs id,
    consuming_one_job_preserves_other_jobs jobs id other apart, second_read_without_new_output_is_empty jobs id⟩

theorem j2_suffix (jobs : Registry) (id : Model.JobId) (text : String) (running : (jobs id).status = .running) :
    (consume (writeJob (consume jobs id).2 id text) id).1 = Model.jobChunk text :=
  later_read_returns_only_the_new_suffix jobs id text running

end Unit19.Spec
