import ApprovalProfile
import StockEventData
import «ApprovalSourceProgram.types»

namespace HarnessSecurity.ApprovalSources
open ApprovalProfile WebApproval Pure

abbrev Literal := {key : String // key ∈ subscriptionLiteralNames.toList}

theorem literal_separation : ask ∉ subscriptionLiteralNames.toList := by decide

theorem client_separation (draw name : String) : subscriptionPrivateKey draw name ≠ ask := by
  intro eq
  have first := congrArg (fun s : String => s.toList.head?) eq
  simp [subscriptionPrivateKey,ask,String.toList_append] at first

theorem same_client_event (draw left right : String) :
    subscriptionPrivateKey draw left = subscriptionPrivateKey draw right ↔ left = right := by
  simp [subscriptionPrivateKey]

def hostNames := StockEventData.catalog.map Prod.fst

theorem host_approval_row :
    StockEventData.catalog.filter (fun p => p.1 == ask) = [(ask,.waterfall)] := by decide

/-- The table installs the approval callback second. A partial registration
    consumes the same prefix as Array.map before it returns or throws. -/
theorem prefix_asks (count : Nat) :
    ((hostNames.take count).filter (· == ask)) = if 2 ≤ count then [ask] else [] := by
  cases count with
  | zero => rfl
  | succ count =>
    cases count with
    | zero => rfl
    | succ n =>
      have shape : hostNames = "agent-preset/selected" :: ask :: hostNames.drop 2 := by decide
      have absent : ask ∉ hostNames.drop 2 := by decide
      have unused : (((hostNames.drop 2).take n).filter (· == ask)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro x mem
        have different : x ≠ ask := fun eq => absent (eq ▸ List.mem_of_mem_take mem)
        simpa using different
      rw [shape]
      simpa [List.take_succ_cons,ask] using congrArg (List.cons ask) unused

/-- One prefix of a Host source mount, a literal call, a Client subscription,
    a registration on another emitter, or invocation of an ask disposer. -/
inductive Action
  | mount (context count : Nat)
  | literal (key : Literal) (ctx : Nat) (globalHook prepend : Bool)
  | client (draw name : String) (ctx : Nat)
  | acp (ctx : Nat)
  | sdk (ctx : Nat)
  | separate
  | dispose (bound : Nat)

def changes : Action → List Change
  | .mount ctx count => (hostNames.take count).map (fun name => .add name ctx false false)
  | .literal key ctx g p => [.add key.val ctx g p]
  | .client draw name ctx => [.add (subscriptionPrivateKey draw name) ctx false false]
  | .acp ctx => if "@deepseek-ai/dsh-acp" ∈ knownHost profileWEB then [.add ask ctx false false] else []
  | .sdk ctx => if "@deepseek-ai/dsh-sdk-jsonrpc-server" ∈ knownHost profileWEB then [.add ask ctx false false] else []
  | .separate => []
  | .dispose id => [.remove ask id]

/-- Observable effect on the approval event's own registry. -/
def projected : Action → Change
  | .mount ctx count => if 2 ≤ count then .add ask ctx false false else .remove "" 0
  | .dispose id => .remove ask id
  | _ => .remove "" 0

private theorem names_filter (names : List String) (ctx : Nat) (s : Registry) :
    replay s (names.map (fun n => .add n ctx false false)) =
    replay s ((names.filter (· == ask)).map (fun n => .add n ctx false false)) := by
  induction names generalizing s with
  | nil => rfl
  | cons n ns ih =>
    by_cases eq : n = ask
    · subst n; simpa [replay] using ih (step s (.add ask ctx false false))
    · simpa [replay,step,eq] using ih s

theorem action_refines (op : Action) (s : Registry) :
    replay s (changes op) = step s (projected op) := by
  cases op with
  | mount ctx count =>
    rw [changes,names_filter,prefix_asks]
    by_cases reached : 2 ≤ count <;> simp [projected,reached,replay,step,ask]
  | client draw name ctx =>
    have blank : "" ≠ ask := by decide
    simp [changes,projected,replay,step,client_separation,blank]
  | literal key ctx g p =>
    have different : key.val ≠ ask := fun h => literal_separation (h ▸ key.property)
    have blank : "" ≠ ask := by decide
    simp [changes,projected,replay,step,different,blank]
  | acp ctx | sdk ctx => simp [changes,shipped_hosts.1,projected,replay,step,ask]
  | separate => rfl
  | dispose => rfl

def registry (s : Registry) (ops : List Action) := replay s (ops.flatMap changes)

theorem history_refines (s : Registry) (ops : List Action) :
    registry s ops = replay s (ops.map projected) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change (changes op ++ ops.flatMap changes).foldl step s = _
    rw [List.foldl_append]
    exact (ih _).trans (by rw [show (changes op).foldl step s = step s (projected op) from action_refines ..]; rfl)

private theorem split_map (f : α → β) (xs : List α) (pre : List β) (v : β) (post : List β)
    (eq : xs.map f = pre ++ v :: post) :
    ∃ before x after, xs = before ++ x :: after ∧ pre = before.map f ∧ v = f x ∧ post = after.map f := by
  induction pre generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at eq
    | cons x tail => simp at eq; exact ⟨[],x,tail,rfl,rfl,eq.1.symm,eq.2.symm⟩
  | cons hd tl ih =>
    cases xs with
    | nil => simp at eq
    | cons x tail =>
      obtain ⟨head,rest⟩ := List.cons.inj eq
      obtain ⟨before,k,after,rfl,rfl,rfl,rfl⟩ := ih tail rest
      exact ⟨x :: before,k,after,rfl,by simp [head],rfl,rfl⟩

def empty : Registry := ⟨0,[]⟩

/-- Trace a callback selected by Cordis to its exact allocation ordinal and
    mounting context, allowing arbitrarily many old and replacement sources. -/
theorem selected_origin (ops : List Action) (hasFilter : Bool) (accepts : Nat → Bool) (id : Nat)
    (selected : id ∈ snapshot (registry empty ops) hasFilter accepts) :
    ∃ pre ctx count post, ops = pre ++ .mount ctx count :: post ∧ 2 ≤ count ∧ id = (registry empty pre).fresh ∧
      (hasFilter = false ∨ accepts ctx = true) ∧ .dispose id ∉ post := by
  obtain ⟨h,sel,rfl⟩ := List.mem_map.mp selected
  obtain ⟨mem,gate⟩ := List.mem_filter.mp sel
  rw [history_refines] at mem
  have born := registration_origin empty (ops.map projected) h (by simp [valid,empty]) mem
  rcases born with impossible | ⟨pre,action,post,eq,new,live⟩
  · simp [empty] at impossible
  obtain ⟨before,op,after,order,rfl,rfl,rfl⟩ := split_map projected ops pre action post eq
  cases op with
  | acp | sdk | separate | literal | client | dispose => simp [projected,birth] at new
  | mount ctx count =>
    have reached : 2 ≤ count := by
      by_contra notReached
      simp [projected,notReached,birth] at new
    simp [projected,reached,birth] at new
    subst h
    change wfSelect false hasFilter (accepts ctx) = true at gate
    refine ⟨before,ctx,count,after,order,reached,by rw [history_refines],by simpa [wfSelect] using gate,?_⟩
    intro removed
    have bad := live _ (List.mem_map_of_mem removed (f := projected))
    simp [projected,disposed] at bad

/-- Each registered source owns a different forwarding invocation, queue
    and reply. Only a fallthrough at an earlier source evaluates the suffix. -/
def answer (attempt : Nat → Attempt) : List Nat → Completion
  | [] => .value webDefaultAnswer
  | id::xs => completion (attempt id).source (answer attempt xs)

def claimed (a : Attempt) := forwarded a.scope ∧ ownerGrant a

private theorem claims_iff (a : Attempt) : a.source = .web "allowed-once" ↔ claimed a := by
  have test := grant_origin_iff {a with downstream := .waiting}
  change completion a.source .waiting = .value "allowed-once" ↔ claimed a ∨ _ at test
  cases e : a.source <;> simp_all [completion]

theorem first_grant_iff (attempt : Nat → Attempt) (ids : List Nat) :
    answer attempt ids = .value "allowed-once" ↔
    ∃ pre id post, ids = pre ++ id :: post ∧ (∀ k ∈ pre, (attempt k).source = .next) ∧ claimed (attempt id) := by
  induction ids with
  | nil => simp [answer,webDefaultAnswer]
  | cons head tail ih =>
    have split : answer attempt (head :: tail) = .value "allowed-once" ↔
        claimed (attempt head) ∨ ((attempt head).source = .next ∧ answer attempt tail = .value "allowed-once") := by
      rw [← claims_iff]; cases e : (attempt head).source <;> simp [answer,e,completion]
    rw [split,ih]
    constructor
    · rintro (now | ⟨pass,pre,id,post,eq,prior,yes⟩)
      · exact ⟨[],head,tail,rfl,by simp,now⟩
      · exact ⟨head :: pre,id,post,by simp [eq],by simpa [pass] using prior,yes⟩
    · rintro ⟨pre,id,post,eq,prior,yes⟩
      cases pre with
      | nil => cases eq; exact .inl yes
      | cons first rest =>
        cases eq
        exact .inr ⟨prior _ (by simp),rest,id,post,rfl,fun k m => prior k (by simp [m]),yes⟩

def prepare (ops : List Action) (hasFilter : Bool) (accepts : Nat → Bool) (attempt : Nat → Attempt)
    (ticks : List Tick) (c : Checks) (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json) :=
  let ids := snapshot (registry empty ops) hasFilter accepts
  let events := ticks.filterMap (event (answer attempt ids))
  let rows := ApprovalRace.publish log middle q ta td c.turn c.asked c.decided (ApprovalRace.decide true c.early c.policy events)
  (rows.1,ApprovalRace.dispatch c.service c.agent rows.2 c.guardDenied c.caller c.late)

def visited (attempt : Nat → Attempt) : List Nat → List Nat
  | [] => []
  | id :: tail => id :: (if (attempt id).source = .next then visited attempt tail else [])

theorem visit_grant (attempt : Nat → Attempt) (pre : List Nat) (id : Nat) (post : List Nat)
    (pass : ∀ k ∈ pre, (attempt k).source = .next) (yes : claimed (attempt id)) :
    visited attempt (pre ++ id :: post) = pre ++ [id] := by
  have winner := (claims_iff _).mpr yes
  induction pre with
  | nil => simp [visited,winner]
  | cons k rest ih => simp [visited,pass k (by simp),ih (fun row m => pass row (by simp [m]))]

/-- No assumption about the final callback list or later eligible registrations.
    Quantification is over histories of the covered stock subscription paths. -/
theorem dispatch_from_mount (ops : List Action) (hasFilter : Bool) (accepts : Nat → Bool) (attempt : Nat → Attempt)
    (ticks : List Tick) (c : Checks) (log middle : List Lean.Json) (q : ApprovalLog.Ask) (ta td : Lean.Json)
    (hit : (prepare ops hasFilter accepts attempt ticks c log middle q ta td).2 = true) :
    ∃ before ctx count after id prior later, ops = before ++ .mount ctx count :: after ∧ 2 ≤ count ∧
      id = (registry empty before).fresh ∧ .dispose id ∉ after ∧ (hasFilter = false ∨ accepts ctx = true) ∧
      snapshot (registry empty ops) hasFilter accepts = prior ++ id :: later ∧
      (∀ k ∈ prior, (attempt k).source = .next) ∧ claimed (attempt id) ∧
      visited attempt (snapshot (registry empty ops) hasFilter accepts) = prior ++ [id] ∧
      (prepare ops hasFilter accepts attempt ticks c log middle q ta td).1 = log ++
        [ApprovalLog.askedRow q log.length ta] ++ middle ++
        [ApprovalLog.decidedRow q.id "allowed-once" (log.length+1+middle.length) td] := by
  let ids := snapshot (registry empty ops) hasFilter accepts
  let events := ticks.filterMap (event (answer attempt ids))
  obtain ⟨pre,between,post,order,_,_⟩ := ApprovalRace.dispatched_answer_origin log middle q ta td
    c.turn c.asked c.decided c.service c.agent c.early c.guardDenied c.caller c.late c.policy events hit
  have mem : ApprovalRace.Event.answer "allowed-once" ∈ events := by simp [order]
  obtain ⟨tick,_,mark⟩ := List.mem_filterMap.mp mem
  have grant : answer attempt ids = .value "allowed-once" := by
    cases tick <;> cases h : answer attempt ids <;> simp_all [event]
  obtain ⟨prior,id,later,split,pass,yes⟩ := (first_grant_iff attempt ids).mp grant
  obtain ⟨before,ctx,count,after,cut,reached,fresh,scope,survived⟩ := selected_origin ops hasFilter accepts id (by change id ∈ ids; simp [split])
  exact ⟨before,ctx,count,after,id,prior,later,cut,reached,fresh,survived,scope,split,pass,yes,
    by change visited attempt ids = _; rw [split]; exact visit_grant attempt prior id later pass yes,
    ApprovalRace.dispatched_audit_pair log middle q ta td c.turn c.asked c.decided c.service c.agent c.early
      true c.guardDenied c.caller c.late c.policy events hit⟩

/-- Necessary and sufficient conditions, including when no source is mounted,
    a prior source holds the request, or a later guard rejects an approved ask. -/
theorem stock_dispatch_iff (ops : List Action) (hasFilter : Bool) (accepts : Nat → Bool)
    (attempt : Nat → Attempt) (ticks : List Tick) (c : Checks) (log middle : List Lean.Json)
    (q : ApprovalLog.Ask) (ta td : Lean.Json) :
    (prepare ops hasFilter accepts attempt ticks c log middle q ta td).2 = true ↔
    (∃ pre id post, snapshot (registry empty ops) hasFilter accepts = pre ++ id :: post ∧
      (∀ k ∈ pre, (attempt k).source = .next) ∧ claimed (attempt id)) ∧
    c.service = true ∧ c.agent = true ∧ c.turn = true ∧ c.asked = true ∧ c.decided = true ∧
    c.guardDenied = false ∧ c.late = false ∧ c.early = false ∧ c.policy ≠ "never" ∧ timelyGrant ticks := by
  let ids := snapshot (registry empty ops) hasFilter accepts
  let events := ticks.filterMap (event (answer attempt ids))
  have gate := ApprovalRace.asked_dispatch_iff log middle q ta td c.turn c.asked c.decided c.service c.agent
    c.early c.guardDenied c.caller c.late c.policy events
  constructor
  · intro hit
    obtain ⟨_,_,_,_,id,pre,post,_,_,_,_,_,split,passed,yes,_,_⟩ :=
      dispatch_from_mount ops hasFilter accepts attempt ticks c log middle q ta td hit
    have source := (first_grant_iff attempt ids).mpr ⟨pre,id,post,split,passed,yes⟩
    exact ⟨⟨pre,id,post,split,passed,yes⟩,by simpa only [events,source,timelyGrant] using gate.mp hit⟩
  · rintro ⟨winner,checks⟩
    have source := (first_grant_iff attempt ids).mpr winner
    apply gate.mpr
    simpa only [events,source,timelyGrant] using checks

end HarnessSecurity.ApprovalSources
