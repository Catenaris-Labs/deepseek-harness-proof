import Model.Session
import Model.System
import Model.Proofs.System
import Model.Services
import Model.Surface
import Model.Cards
import Model.Proofs.Cards
import Model.Recovery
import Model.Proofs.Recovery
import Model.Types

namespace Model

theorem rejected_signal_stutters (s : SessionState) (k : CardOccurrence) (op : SurfaceOp)
    (denied : acceptsSignal s k op = false) : sessionStep s (.signal k op) = s := by
  have unchanged : putAt s.surfaces k (s.surfaces k) = s.surfaces := by
    funext j; by_cases eq : j = k <;> simp [putAt,eq]
  have asks : decidePeer s k op = s.asks := by
    cases op <;> try rfl
    simp only [decidePeer,denied,Bool.false_eq_true,ite_false]
  simp only [sessionStep,applySignal,denied,Bool.false_eq_true,ite_false,unchanged,asks]

theorem original_leaves_ask_open (s : SessionState) (a : ApprovalId) :
    ((recoveryMachine false).step s .restart).asks a = s.asks a := rfl

theorem send_after_replace (s : SessionState) (digest : List UInt8 → String) (replacement : List UInt8)
    (different : digest replacement ≠ digest s.file.file) :
    let url := digest s.file.file
    let cut := (sessionMachine.runFrom s [.fileEvent (.openUrl (some url)),.fileEvent (.replace replacement)]).file
    sendFile true digest cut = some (.ok s.file.file) ∧
    sendFile false digest cut = some (.ok replacement) ∧ digest replacement ≠ url := by
  exact ⟨by simp [sendFile,sessionMachine,Smh.Machine.runFrom,sessionStep,transferMachine],
         by simp [sendFile,sessionMachine,Smh.Machine.runFrom,sessionStep,transferMachine], different⟩

theorem restart_closes_pending_and_restores_header (s : SessionState) (k : CardOccurrence)
    (id : ApprovalId) (row : RunSlot) (seen : s.runs k = some row)
    (pending : s.asks id = some ⟨k,none⟩) (missing : row.result = none) (unstarted : row.started = none) :
    let cold := sessionStep s .restart
    cold.asks id = some ⟨k,some .cancelled⟩ ∧
    (cold.runs k).map RunSlot.head = some row.declared ∧
    (cold.runs k).bind RunSlot.result = some .notStarted := by
  simp [sessionStep, seen, pending, closeApproval, RunSlot.head, RunSlot.close, missing, unstarted]

theorem late_result_is_scoped (s : SessionState) (old fresh : CardOccurrence)
    (different : old ≠ fresh) (failed : Bool) (values : List String) :
    (sessionStep s (.result old failed values)).runs fresh = s.runs fresh := by
  simp [sessionStep, updateRun, putAt, Ne.symm different]

theorem late_reply_keeps_other_approval (s : SessionState) (old fresh : ApprovalId)
    (different : old ≠ fresh) (d : ReplyDecision) :
    (sessionStep s (.answer old d)).asks fresh = s.asks fresh := by
  simp [sessionStep, putAt, Ne.symm different]

theorem resubmit_keeps_claimed_message (p retry : PromptIdentity) (target : Bool)
    (same : retry.requestId = p.requestId) :
    (sessionMachine.run [.submit p target, .claim true, .restart, .submit retry target]).prompts =
      [⟨p,target,.queued⟩] := by
  cases target <;> simp [sessionMachine, Smh.Machine.run, Smh.Machine.runFrom, sessionStep,
    claimRows, promptJournal, same]

theorem opened_snapshot_survives_replacement (s : SessionState) (url : Option String) (bs : List UInt8) :
    (sessionMachine.runFrom s [.fileEvent (.openUrl url), .fileEvent (.replace bs)]).file.snapshot =
      some (url,s.file.file) := rfl

theorem captured_response_binds_bytes (digest : List UInt8 → String) (url : Option String)
    (bytes body : List UInt8) (ok : snapshotReply digest url bytes = .ok body) :
    url = some (digest body) ∧ body = bytes := by
  unfold snapshotReply at ok
  split at ok <;> simp_all

theorem close_twice (r : RunSlot) : r.close.close = r.close := by
  cases r with
  | mk head started result phase parent root =>
    cases result <;> cases started <;> cases phase <;> rfl

theorem restart_twice (s : SessionState) :
    sessionStep (sessionStep s .restart) .restart = sessionStep s .restart := by
  simp only [sessionStep, Option.map_map, List.map_map, List.map_nil, List.append_nil]
  congr 1
  · funext k; cases s.runs k <;> simp [Function.comp_def, close_twice]
  · funext id; cases s.asks id with
    | none => rfl
    | some a => cases a with | mk owner d => cases d <;> rfl
  · apply List.map_congr_left; intro r _
    cases r with | mk p b place => cases place <;> rfl

theorem stale_finish_cannot_publish_for_reused_id (s : SessionState) (old fresh : CardOccurrence)
    (distinct : old ≠ fresh) (v : String) :
    (sessionStep s (.finish old v)).runs fresh = s.runs fresh := by
  simp [sessionStep, updateRun, putAt, Ne.symm distinct]

theorem stale_suffix_preserves_new_occurrence (s : SessionState) (old fresh : CardOccurrence)
    (a b : ApprovalId) (different : fresh ≠ old) (separate : b ≠ a)
    (events : List StaleMessage) :
    let after := (sessionProtocol s (staleOp old a)).run events
    after.runs fresh = s.runs fresh ∧ after.asks b = s.asks b := by
  induction events generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e rest ih =>
    obtain ⟨run,ask⟩ := ih (sessionStep s (staleOp old a e))
    refine ⟨run.trans ?_,ask.trans ?_⟩ <;> cases e <;>
      simp [staleOp,sessionStep,updateRun,putAt,different,separate]

theorem ptc_root_and_depth (p : PtcCursor) (path : List PtcEdge) :
    let leaf := (ptcMachine p).run path
    leaf.root = p.root ∧ leaf.ancestors.length = p.ancestors.length + path.length := by
  induction path generalizing p with
  | nil => simp [ptcMachine, Smh.Machine.run, Smh.Machine.runFrom]
  | cons e es ih =>
    obtain ⟨h, length⟩ := ih (descendPtc p e)
    exact ⟨h, by simpa [ptcMachine, Smh.Machine.run, Smh.Machine.runFrom, descendPtc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using length⟩

theorem session_spawn_matches_cursor (s : SessionState) (p : PtcCursor) (r : RunSlot)
    (e : PtcEdge) (args : String) (present : s.runs p.current = some r)
    (root : r.root = p.root) (fresh : s.runs (descendPtc p e).current = none) :
    let child := descendPtc p e
    let next := sessionStep s (.spawn p.current e.ordinal e.turn e.step ⟨e.name,args⟩)
    (next.runs child.current).map (fun slot => (slot.parent, slot.root)) =
      some (child.ancestors.head?,child.root) := by
  change s.runs (childOccurrence p.current e.ordinal e.turn e.step) = none at fresh
  simp [sessionStep, present, insertRun, descendPtc, putAt, fresh, root]

def journalProjection (watched : SessionId) : Smh.Refinement hostJournal sessionMachine where
  state host := host watched
  event e := if watched = e.session then some e.op else none
  init := rfl
  step host e := by by_cases h : watched = e.session <;> simp [hostJournal, sessionMachine, putAt, h]

theorem spawned_path_preserves_lineage (s : SessionState) (p : PtcCursor) (path : List PtcEdge)
    (r : RunSlot) (present : s.runs p.current = some r) (root : r.root = p.root)
    (parent : r.parent = p.ancestors.head?) (out : SessionState) (ran : spawnPath s p path = some out) :
    let leaf := (ptcMachine p).run path
    ∃ slot, out.runs leaf.current = some slot ∧ slot.parent = leaf.ancestors.head? ∧ slot.root = p.root := by
  induction path generalizing s p r with
  | nil => simp [spawnPath] at ran; subst out; exact ⟨r,present,parent,root⟩
  | cons e rest ih =>
    simp only [spawnPath] at ran
    split at ran
    · contradiction
    · rename_i fresh
      have empty : s.runs (descendPtc p e).current = none := by simpa using fresh
      have h := session_spawn_matches_cursor s p r e e.args present root empty
      dsimp only at h
      cases got : (sessionStep s (.spawn p.current e.ordinal e.turn e.step ⟨e.name,e.args⟩)).runs
          (descendPtc p e).current with
      | none => simp [got] at h
      | some child =>
        simp [got] at h
        exact ih _ (descendPtc p e) child got h.2 h.1 ran

end Model
