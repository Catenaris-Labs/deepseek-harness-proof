import PolicyWarningData

namespace HarnessSecurity.PolicyWarnings
open Refusal Remote PolicyWarningData

/-- A registration's object identity is distinct from its public principal kind.
    ε is the thrown value, with no conversion to a printable representation. -/
inductive Event (ε : Type)
  | fault (id : Nat) (kind purpose : String) (err : ε)
  | invalidate

def step (seen : List Nat) : Event ε → List Nat × List (Warning ε)
  | .fault id kind purpose err => report seen id kind purpose err
  | .invalidate => (invalidate seen,[])

def run (seen : List Nat) : List (Event ε) → List Nat × List (Warning ε)
  | [] => (seen,[])
  | ev :: rest =>
    let (next,now) := step seen ev
    let (final,later) := run next rest
    (final,now ++ later)

theorem run_append (seen : List Nat) (xs ys : List (Event ε)) :
    run seen (xs ++ ys) = ((run (run seen xs).1 ys).1,(run seen xs).2 ++ (run (run seen xs).1 ys).2) := by
  induction xs generalizing seen with
  | nil => simp [run]
  | cons x xs ih => simp [run,ih,List.append_assoc]

/-- Predict the suppression bit from the history alone, inspecting newest events
    first. Invalidating any principal clears every registration's suppression bit. -/
def already (id : Nat) (initial : List Nat) : List (Event ε) → Bool
  | [] => initial.contains id
  | .invalidate :: _ => false
  | .fault other _ _ _ :: prior => id == other || already id initial prior

private theorem already_append (id : Nat) (initial : List Nat) (x : Event ε) (rev : List (Event ε)) :
    already id initial (rev ++ [x]) = already id (step initial x).1 rev := by
  induction rev with
  | nil =>
    cases x with
    | invalidate => rfl
    | fault other k p e =>
      by_cases h : other ∈ initial <;> by_cases eq : id = other <;> simp_all [already,step,report]
  | cons y ys ih => cases y <;> simp [already,ih]

theorem suppression_exact (id : Nat) (initial : List Nat) (history : List (Event ε)) :
    (run initial history).1.contains id = already id initial history.reverse := by
  induction history generalizing initial with
  | nil => rfl
  | cons x xs ih => simpa [run,List.reverse_cons,already_append] using ih (step initial x).1

def payloads (warnings : List (Warning ε)) : List ε :=
  warnings.filterMap fun w => match w with | .heading _ => none | .payload e => some e

/-- At the logger boundary the first fault for this identity after a reset
    sends the original thrown value once; later faults send neither warn call. -/
theorem payload_after (id : Nat) (initial : List Nat) (history : List (Event ε)) (kind purpose : String) (err : ε) :
    payloads (run initial (history ++ [.fault id kind purpose err])).2 =
      payloads (run initial history).2 ++ (if already id initial history.reverse then [] else [err]) := by
  rw [run_append,← suppression_exact]
  by_cases h : id ∈ (run initial history).1 <;> simp [run,step,report,h,payloads]

/-- Compute the first throwing condition while preserving the exact prior
    refusal tracked by the policy. Skipped and later conditions contribute no fault. -/
def evaluate (r : Resource) (a : String) (n : Nat) : List Rule → Option String → Evaluation × Option String
  | [], seen => (.refuse seen,none)
  | rule :: tail, seen =>
    let row := observe n r rule
    let b := row.binding
    let hit := eligible b r.kind (idKey r.id) a
    let branch := Pure.dshBindingStep (!hit) b.hasCondition b.threw b.decision
    if branch = "allow" then (.allow,none)
    else if branch = "fail" then
      (.failed,rule.condition.bind fun cb => match cb n r with | .failed e => some e | _ => none)
    else evaluate r a n tail (if hit then seen.orElse (fun _ => some row.reason) else seen)

theorem evaluate_agrees (r : Resource) (a : String) (n : Nat) (rules : List Rule) (seen : Option String) :
    (evaluate r a n rules seen).1 = scan r a (rules.map (observe n r)) seen := by
  induction rules generalizing seen with
  | nil => rfl
  | cons b bs ih => simp only [evaluate,List.map_cons,scan]; split <;> first | rfl | (split <;> first | rfl | apply ih)

/-- Exactly the rule whose callback failed supplies the exception. A skipped
    rule's private answer can never become the warning argument. -/
theorem condition_origin (r : Resource) (a : String) (n : Nat) (rules : List Rule)
    (seen : Option String) (err : String) (fault : (evaluate r a n rules seen).2 = some err) :
    ∃ rule ∈ rules, eligible (observe n r rule).binding r.kind (idKey r.id) a = true ∧
      ∃ cb, rule.condition = some cb ∧ cb n r = .failed err := by
  induction rules generalizing seen with
  | nil => simp [evaluate] at fault
  | cons b bs ih =>
    simp only [evaluate] at fault
    split at fault
    · cases fault
    split at fault
    next fail =>
      have hit : eligible (observe n r b).binding r.kind (idKey r.id) a = true := by
        cases h : eligible (observe n r b).binding r.kind (idKey r.id) a <;>
          simp_all [Pure.dshBindingStep]
      cases c : b.condition with
      | none => simp [c] at fault
      | some cb =>
        cases answer : cb n r <;> simp [c,answer] at fault
        subst err
        exact ⟨b,by simp,hit,cb,c,answer⟩
    next =>
      obtain ⟨rule,mem,ok,origin⟩ := ih _ fault
      exact ⟨rule,List.mem_cons_of_mem _ mem,ok,origin⟩

def resources (rules : List Rule) (ex : Explanation) (a : String) : Nat → List Resource → Option String × Option (String × String)
  | _, [] => (none,none)
  | n, r::rs =>
    let (ev,fault) := evaluate r a n rules none
    match ev with
    | .allow => resources rules ex a (n+1) rs
    | .failed => (some RefusalData.policyFailed,fault.map (fun err => (condition a,err)))
    | .refuse reason =>
      (some (reason.getD (fallback ex)), match reason,ex with | none,.failed err => some (explanation a,err) | _,_ => none)

theorem resources_agree (rules : List Rule) (ex : Explanation) (a : String) (n : Nat) (rs : List Resource) :
    (resources rules ex a n rs).1 = check rules ex a n rs := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    have same := evaluate_agrees r a n rules none
    cases h : evaluate r a n rules none with
    | mk ev f => cases ev <;> simp [h] at same <;> simp [resources,check,h,← same,ih]

/-- Every reported resource-phase fault has a source in this invocation:
    explain threw, or the policy actually evaluated a matching condition on
    an indexed resource of this request. -/
theorem resource_origin (rules : List Rule) (ex : Explanation) (a : String) (n : Nat)
    (rs : List Resource) (purpose err : String) (h : (resources rules ex a n rs).2 = some (purpose,err)) :
    (resources rules ex a n rs).1 = some RefusalData.policyFailed ∧
    ((purpose = explanation a ∧ ex = .failed err) ∨
      (purpose = condition a ∧ ∃ i r, rs[i]? = some r ∧ ∃ rule ∈ rules,
        eligible (observe (n+i) r rule).binding r.kind (idKey r.id) a = true ∧
        ∃ cb, rule.condition = some cb ∧ cb (n+i) r = .failed err)) := by
  induction rs generalizing n with
  | nil => simp [resources] at h
  | cons r rs ih =>
    cases pair : evaluate r a n rules none with
    | mk ev f =>
      cases ev with
      | allow =>
        simp only [resources,pair] at h ⊢
        obtain ⟨denied,origin⟩ := ih _ h
        refine ⟨denied,?_⟩
        rcases origin with hx | ⟨hp,i,r2,hi,rest⟩
        · exact Or.inl hx
        · exact Or.inr ⟨hp,i+1,r2,by simpa using hi,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest⟩
      | failed =>
        cases f with
        | none => simp [resources,pair] at h
        | some e =>
          simp [resources,pair] at h
          obtain ⟨rfl,rfl⟩ := h
          have atHead := condition_origin r a n rules none e (by simp [pair])
          exact ⟨by simp [resources,pair],Or.inr ⟨rfl,0,r,rfl,by simpa using atHead⟩⟩
      | refuse reason =>
        cases reason <;> cases ex <;> simp_all [resources,fallback]

def decide (owner : Bool) (a : String) (gs : IdGroups) (p : Policy) : Option String × Option (String × String) :=
  if owner then (none,none) else match callResources gs with
  | none => (some RefusalData.invalid,none)
  | some rs =>
    if Pure.dshRemoteException false a then (none,none) else match p with
    | .absent => (some RefusalData.noAllow,none)
    | .failed err => (some RefusalData.policyFailed,some (listing a,err))
    | .installed rules ex => resources rules ex a 0 rs

theorem decision_agrees (owner : Bool) (a : String) (gs : IdGroups) (p : Policy) :
    (decide owner a gs p).1 = decision owner a gs p := by
  cases owner <;> cases h : callResources gs <;> cases hx : Pure.dshRemoteException false a <;> cases p <;>
    simp [decide,decision,policyResult,h,hx,resources_agree]

def observeCall (seen : List Nat) (entry : Nat) (kind : String) (owner : Bool) (a : String) (gs : IdGroups) (p : Policy) :=
  match (decide owner a gs p).2 with
  | none => (seen,[])
  | some (purpose,err) => report seen entry kind purpose err

inductive Action
  | invalidate
  | request (entry : Nat) (kind : String) (owner : Bool) (action : String) (groups : IdGroups) (policy : Policy)

def eventOf : Action → Option (Event String)
  | .invalidate => some .invalidate
  | .request id kind owner a gs p =>
    (decide owner a gs p).2.map fun (purpose,err) => .fault id kind purpose err

def calls (seen : List Nat) : List Action → List Nat × List (Warning String)
  | [] => (seen,[])
  | action :: rest =>
    let (next,now) := match action with
      | .invalidate => (invalidate seen,[])
      | .request id kind owner a gs p => observeCall seen id kind owner a gs p
    let (final,later) := calls next rest
    (final,now ++ later)

/-- Submitting arbitrary calls interspersed with invalidations emits exactly
    the warning trace obtained by retaining resets and reached callback faults. -/
theorem call_history (seen : List Nat) (actions : List Action) :
    calls seen actions = run seen (actions.filterMap eventOf) := by
  induction actions generalizing seen with
  | nil => rfl
  | cons act rest ih =>
    cases act with
    | invalidate => simp [calls,eventOf,run,step,ih]
    | request id kind owner a gs p =>
      cases h : (decide owner a gs p).2 with
      | none => simp [calls,observeCall,eventOf,h,ih]
      | some pair => rcases pair with ⟨purpose,err⟩; simp [calls,observeCall,eventOf,h,run,step,ih]

theorem next_fault_payload (seen : List Nat) (history : List Action)
    (id : Nat) (kind a : String) (owner : Bool) (gs : IdGroups) (p : Policy) (purpose err : String)
    (fault : (decide owner a gs p).2 = some (purpose,err)) :
    payloads (calls seen (history ++ [.request id kind owner a gs p])).2 =
      payloads (calls seen history).2 ++
        (if already id seen (history.filterMap eventOf).reverse then [] else [err]) := by
  simp only [call_history,List.filterMap_append,List.filterMap_cons,eventOf,fault,Option.map_some,List.filterMap_nil]
  exact payload_after id seen _ kind purpose err

/-- Every caught exception carried to report belongs to a denied request;
    the report site distinguishes listing bindings from evaluating a resource. -/
theorem fault_origin (owner : Bool) (a : String) (gs : IdGroups) (p : Policy) (purpose err : String)
    (recorded : (decide owner a gs p).2 = some (purpose,err)) :
    decision owner a gs p = some RefusalData.policyFailed ∧ owner = false ∧
    ∃ rs, callResources gs = some rs ∧ Pure.dshRemoteException false a = false ∧
      ((p = .failed err ∧ purpose = listing a) ∨
        ∃ rules ex, p = .installed rules ex ∧
          ((purpose = explanation a ∧ ex = .failed err) ∨
            (purpose = condition a ∧ ∃ i r, rs[i]? = some r ∧ ∃ rule ∈ rules,
              eligible (observe i r rule).binding r.kind (idKey r.id) a = true ∧
              ∃ cb, rule.condition = some cb ∧ cb i r = .failed err))) := by
  cases owner with
  | true => simp [decide] at recorded
  | false =>
    cases groups : callResources gs with
    | none => simp [decide,groups] at recorded
    | some rs =>
      cases special : Pure.dshRemoteException false a with
      | true => simp [decide,groups,special] at recorded
      | false =>
        cases p with
        | absent => simp [decide,groups,special] at recorded
        | failed e =>
          simp [decide,groups,special] at recorded
          obtain ⟨rfl,rfl⟩ := recorded
          exact ⟨by simp [decision,groups,special,policyResult],rfl,rs,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
        | installed rules ex =>
          have pair := resource_origin rules ex a 0 rs purpose err (by simpa [decide,groups,special] using recorded)
          refine ⟨?_,rfl,rs,rfl,rfl,Or.inr ⟨rules,ex,rfl,by simpa using pair.2⟩⟩
          simpa [decision,groups,special,policyResult,resources_agree] using pair.1

/-- In the absence of a registered policy no policy callback can feed the Host
    logger, including the resource-invalid and owner/follow cases. -/
theorem absent_quiet (seen : List Nat) (id : Nat) (kind a : String) (owner : Bool) (gs : IdGroups) :
    observeCall seen id kind owner a gs .absent = (seen,[]) := by
  cases owner <;> cases h : callResources gs <;> cases hx : Pure.dshRemoteException false a <;>
    simp [observeCall,decide,h,hx]

/-- Exact public response at the access boundary with no registered policy.
    For ordinary non-owners it distinguishes invalid resources from no grant.
    The ids in a valid list and the identity of an invalid reader are absent. -/
theorem absent_response (rpc a : String) (owner : Bool) (groups : IdGroups) :
    rejected rpc owner a groups .absent =
      (if owner then none else if (callResources groups).isNone then some (wire rpc a RefusalData.invalid)
       else if Pure.dshRemoteException false a then none else some (wire rpc a RefusalData.noAllow)) := by
  cases owner <;> cases h : callResources groups <;> cases hx : Pure.dshRemoteException false a <;>
    simp [rejected,decision,policyResult,h,hx]

/-- Over every non-owner call with the same RPC id and action, the only
    resource information distinguished by this access response is validity. -/
theorem absent_public_information (rpc a : String) (left right : IdGroups) :
    rejected rpc false a left .absent = rejected rpc false a right .absent ↔
      (callResources left).isSome = (callResources right).isSome := by
  have distinct : wire rpc a RefusalData.invalid ≠ wire rpc a RefusalData.noAllow := by
    intro h
    have eq := congrArg publicReason h
    simp [reason_visible,RefusalData.invalid,RefusalData.noAllow] at eq
  rw [absent_response,absent_response]
  cases hl : callResources left <;> cases hr : callResources right <;>
    cases hx : Pure.dshRemoteException false a <;> simp [distinct,Ne.symm distinct]

/-- Inventory of explicit bundle mounts and named direct registration sites
    in pinned package sources. It does not model dynamic plugin installation. -/
theorem web_profile_direct_registration :
    webBundles = ["@deepseek-ai/dsh-base","@deepseek-ai/dsh-web-app"] ∧
    directlyMountedPolicyKinds = [] := by decide

/-- Equal public failures can carry different Host payloads on the first warning
    for an installed entry. The exception is not serialized into the RPC body. -/
theorem same_http_distinct_host (kind rpc a : String) (entry : Nat) (left right : String)
    (ordinary : Pure.dshRemoteException false a = false) (diff : left ≠ right) :
    rejected rpc false a [] (.failed left) = rejected rpc false a [] (.failed right) ∧
    (payloads (observeCall [] entry kind false a [] (.failed left)).2 ≠
     payloads (observeCall [] entry kind false a [] (.failed right)).2) := by
  have globals : callResources [] = some [global] := rfl
  simp [rejected,decision,policyResult,observeCall,decide,globals,ordinary,payloads,report,diff]

/-- A public policy-failed reason alone does not establish that a callback
    threw. A policy can explicitly choose the same reason through explain. -/
theorem public_reason_ambiguous (rpc a kind err : String) (id : Nat)
    (ordinary : Pure.dshRemoteException false a = false) :
    rejected rpc false a [] (.installed [] (.reason RefusalData.policyFailed)) =
      rejected rpc false a [] (.failed err) ∧
    payloads (observeCall [] id kind false a [] (.installed [] (.reason RefusalData.policyFailed))).2 = [] ∧
    payloads (observeCall [] id kind false a [] (.failed err)).2 = [err] := by
  have globals : callResources [] = some [global] := rfl
  simp [rejected,decision,policyResult,check,scan,fallback,observeCall,decide,globals,ordinary,
    resources,evaluate,payloads,report]

end HarnessSecurity.PolicyWarnings
