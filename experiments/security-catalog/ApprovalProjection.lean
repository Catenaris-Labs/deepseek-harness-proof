import PresetHistory
import ApprovalLog
import «ApprovalProjectionProgram.types»

namespace HarnessSecurity.ApprovalProjection
open Pure PolicyPersistence PolicyCache PolicyHistory PresetHistory

structure Value where
  policy : Option String
  turnOpen : Bool
  deriving DecidableEq, Repr

def initial : Value := ⟨none,apInitialTurn⟩

def applyEvent (s : Value) (e : E) : Value :=
  ⟨PolicyCache.policy s.policy e, apTurn e.tag s.turnOpen⟩

def run (sid : String) (h : Header) (ops : List Op) :=
  ops.foldl (stepWith applyEvent initial 1 sid h) emptyFor

def effective (s : Value) (configured : Option String) :=
  s.policy.getD (configured.getD "ask")

/-- Both fields of the schema-accepted approvalState row are recovered at
    the same log position, from either post-settlement storage view. -/
theorem whole_state_replay (sid : String) (h : Header) (ops : List Op) :
    let s := run sid h ops
    ∀ row ∈ [s.slot.memory,s.slot.file],
      prepared applyEvent initial 1 row sid h (numbered 0 s.events) =
        .ok (cursor s.events.length) (s.events.foldl applyEvent initial) :=
  projection_replay applyEvent initial 1 sid h ops

private def policyTag (src : Source) := escalationPolicyEvent (observed src).tag
private def payload (src : Source) := (observed src).policy

private theorem fold_rows (xs : List Source) (s : Value) :
    ((xs.map observed).foldl applyEvent s).policy =
      xs.foldl (setField policyTag payload) s.policy := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (applyEvent s (observed x))

/-- A request may change the sandbox field and then fail before the approval
    setter. Across such an interval the approval field retains its prior value. -/
theorem no_policy_edit (s : Value) (events : List E)
    (quiet : ∀ e ∈ events, escalationPolicyEvent e.tag = false) :
    (events.foldl applyEvent s).policy = s.policy := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons,ih _ (fun x h => quiet x (List.mem_cons_of_mem _ h))]
    simp [applyEvent,PolicyCache.policy,quiet e (by simp)]

/-- If the RPC's capacity stops the write before the approval setter, the
    reopened approval override equals the one preceding the entire request.
    The same conclusion covers a switch that legitimately leaves it alone. -/
theorem rpc_without_approval_retains_prior (sid : String) (h : Header)
    (before after : List Op) (c : Call)
    (noWrite : ∀ p, (sid,Presets.Event.policy p) ∉ writes c)
    (cacheOnly : after.filterMap eventOf = []) :
    let ops := before ++ operations sid (.call c) ++ after
    let now := run sid h ops
    let prior := run sid h before
    ∀ row ∈ [now.slot.memory,now.slot.file], ∀ n v,
      prepared applyEvent initial 1 row sid h (numbered 0 now.events) = .ok n v →
      v.policy = (prior.events.foldl applyEvent initial).policy := by
  have quiet : ∀ e ∈ (rows sid (.rpc c)).map observed, escalationPolicyEvent e.tag = false := by
    intro e mem
    obtain ⟨src,member,rfl⟩ := List.mem_map.mp mem
    obtain ⟨⟨dest,edit⟩,written,atSrc⟩ := List.mem_filterMap.mp member
    dsimp only at atSrc
    split at atSrc
    next same =>
      cases atSrc
      subst dest
      cases edit <;> try rfl
      exact False.elim (noWrite _ written)
    next => contradiction
  dsimp only
  intro row member n v seen
  rw [whole_state_replay sid h _ row member] at seen
  rw [← (Cold.ok.inj seen).2]
  simp only [run,projection_events,emptyFor,List.nil_append,cacheOnly,
    List.append_nil, operations, List.filterMap_map,Function.comp_def,eventOf,
    List.foldl_append]
  apply no_policy_edit
  simpa using quiet

def AuthorizedApproval (c : Call) (sid p : String) : Prop :=
  c.request.sid = sid ∧ (c.request.target = "auto" → c.admit = true) ∧
  (c.owner = true ∨ (c.available = true ∧ ∃ i,
    Remote.permittedAt (c.policy c.request) Presets.action i (Remote.session sid))) ∧
  ∃ views bundle, c.read sid = some views ∧ Presets.resolve c.entries c.auto c.request.target = some bundle ∧
    bundle.approval = p ∧ bundle.approval ≠ (Presets.effective c.defaults views.forKnobs).approval

/-- Trace an explicit recovered approval to the exact call and edit which
    wrote it. Later cache operations and partial calls cannot create a writer. -/
theorem last_rpc_approval (sid : String) (h : Header) (plan : List PresetHistory.Action)
    (row : Option (Record Value)) (n : Int) (v : Value) (p : String) (override : v.policy = some p) :
    let s := run sid h (plan.flatMap (operations sid))
    row ∈ [s.slot.memory,s.slot.file] →
    prepared applyEvent initial 1 row sid h (numbered 0 s.events) = .ok n v →
    ∃ pre c tail left right j, ledger sid plan = pre ++ .rpc c (.policy p) :: tail ∧
      (∀ e ∈ tail, escalationPolicyEvent (observed e).tag = false) ∧
      plan = left ++ .call c :: right ∧ (rows sid (.rpc c))[j]? = some (.rpc c (.policy p)) ∧
      pre.length = (ledger sid left).length + j ∧ AuthorizedApproval c sid p := by
  dsimp only
  intro member seen
  rw [whole_state_replay sid h _ row member] at seen
  have got := (congrArg Value.policy (Cold.ok.inj seen).2).trans override
  unfold run at got
  rw [projection_events,route_plan] at got
  change (((ledger sid plan).map observed).foldl applyEvent initial).policy = some p at got
  rw [fold_rows] at got
  rcases last_field_source policyTag payload (ledger sid plan) initial.policy with
    ⟨unchanged,_⟩ | ⟨pre,src,tail,shape,tag,value,last⟩
  · rw [unchanged] at got
    contradiction
  · have atPos : (ledger sid plan)[pre.length]? = some src := by
      rw [shape,List.getElem?_append_right (Nat.le_refl _)]; simp
    obtain ⟨left,c,right,j,planShape,localRow,offset⟩ := locate sid plan pre.length src atPos
    have val := Option.some.inj (value.symm.trans got)
    obtain ⟨⟨dest,edit⟩,written,selected⟩ := List.mem_filterMap.mp (List.mem_of_getElem? localRow)
    dsimp only at selected
    split at selected
    next same =>
      cases selected
      subst dest
      cases edit <;> try contradiction
      case policy raw =>
        change raw = p at val
        subst raw
        obtain ⟨target,auto,auth,views,b,live,found,which⟩ :=
          Presets.switch_log_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ written
        have selectedPolicy : b.approval = p ∧ b.approval ≠ (Presets.effective c.defaults views.forKnobs).approval := by
          rcases which with bad | bad | ⟨diff,eq⟩ <;> simp_all
        exact ⟨pre,c,tail,left,right,j,shape,last,planShape,localRow,offset,target.symm,auto,
          by simpa [← target] using auth,views,b,by simpa [target] using live,found,selectedPolicy⟩
    next => contradiction

/-- The decision sampled on the reopened session uses its restored override,
    the configured fallback and finally ask. It grants only the service's
    normalized one-shot answer, with neither cancellation nor handler failure. -/
theorem recovered_grant_iff (sid : String) (h : Header) (ops : List Op)
    (row : Option (Record Value)) (n : Int) (v : Value) (configured : Option String)
    (raw : String) (early race threw : Bool) :
    let s := run sid h ops
    row ∈ [s.slot.memory,s.slot.file] →
    prepared applyEvent initial 1 row sid h (numbered 0 s.events) = .ok n v →
    (dshAllowsReply (Approval.answer (effective v configured) raw early race threw) = true ↔
      early = false ∧ effective (s.events.foldl applyEvent initial) configured ≠ "never" ∧
      race = false ∧ threw = false ∧ raw = "allowed-once") := by
  dsimp only
  intro member seen
  rw [whole_state_replay sid h ops row member] at seen
  rw [← (Cold.ok.inj seen).2]
  exact Approval.service_grant_iff ..

def askedEvent : E := ⟨auditAskTag,"",""⟩

/-- request first checks turnOpen. The projection used by decide may advance
    while the approval/asked append notifies synchronous observers. -/
def requestAt (prior between : List E) (entry : Value) (configured : Option String)
    (q : Approval.Question) (ask : ApprovalLog.Ask) (log middle : List Lean.Json)
    (ta td : Lean.Json) (askOK decisionOK : Bool) : Option String := Id.run do
  if !entry.turnOpen || !askOK then return none
  let .ok cell := read applyEvent initial (some ⟨prior.length,entry⟩)
    (numbered 0 (prior ++ (askedEvent :: between))) | return none
  let sampled := {q with policy := effective cell.state configured}
  return (ApprovalLog.run log middle ask sampled ta td entry.turnOpen askOK decisionOK).2

theorem request_grant_iff (sid : String) (h : Header) (ops : List Op) (row : Option (Record Value))
    (n : Int) (entry : Value) (between : List E) (cfg : Option String) (q : Approval.Question)
    (ask : ApprovalLog.Ask) (log middle : List Lean.Json) (ta td : Lean.Json) (a d : Bool) :
    let s := run sid h ops
    row ∈ [s.slot.memory,s.slot.file] →
    prepared applyEvent initial 1 row sid h (numbered 0 s.events) = .ok n entry →
    (requestAt s.events between entry cfg q ask log middle ta td a d = some "allowed-once" ↔
      (s.events.foldl applyEvent initial).turnOpen = true ∧ a = true ∧ d = true ∧
      q.earlyAbort = false ∧ effective ((s.events ++ askedEvent :: between).foldl applyEvent initial) cfg ≠ "never" ∧
      q.abortWon = false ∧ q.answerThrew = false ∧ q.raw = "allowed-once") := by
  dsimp only
  intro member seen
  rw [whole_state_replay sid h ops row member] at seen
  obtain ⟨_,rfl⟩ := Cold.ok.inj seen
  generalize (run sid h ops).events = past
  unfold requestAt
  rw [warm_read]
  let sampled := effective ((past ++ askedEvent :: between).foldl applyEvent initial) cfg
  have answer := Approval.service_grant_iff sampled q.raw q.earlyAbort q.abortWon q.answerThrew
  change (Approval.answer sampled q.raw q.earlyAbort q.abortWon q.answerThrew == "allowed-once") = true ↔ _ at answer
  rw [beq_iff_eq] at answer
  cases opening : (past.foldl applyEvent initial).turnOpen <;> cases a <;> cases d <;>
    simp [ApprovalLog.run,ApprovalLog.outcome]
  simpa [sampled] using answer

end HarnessSecurity.ApprovalProjection
