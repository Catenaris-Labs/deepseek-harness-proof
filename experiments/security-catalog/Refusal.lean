import RefusalData
import GatewayApply

namespace HarnessSecurity.Refusal
open Remote RefusalData GatewayApply

/-- Conditions and explain may expose a policy-selected string. Input callbacks
    below are the observations for the fixed action, principal and validated args.
    Repeated evaluations of the same resource can observe different answers. -/
inductive Answer | allow | deny (reason : String) | failed (error : String)
inductive Explanation | absent | reason (s : String) | failed (error : String)

structure Rule where
  resource : Resource
  actions : Array String
  condition : Option (Nat → Resource → Answer)

structure Row where
  binding : Binding
  reason : String

def observe (n : Nat) (r : Resource) (rule : Rule) : Row :=
  let row (cond threw : Bool) (kind reason : String) : Row :=
    ⟨⟨rule.resource.kind,idKey rule.resource.id,rule.actions,cond,threw,kind⟩,reason⟩
  match rule.condition with
  | none => row false false "" ""
  | some f => match f n r with
    | .allow => row true false "allow" ""
    | .deny s => row true false "deny" s
    | .failed _ => row true true "" ""

inductive Policy
  | absent
  | failed (error : String)
  | installed (rules : List Rule) (explain : Explanation)

inductive Evaluation | allow | failed | refuse (reason : Option String)

def scan (r : Resource) (action : String) : List Row → Option String → Evaluation
  | [], seen => .refuse seen
  | row :: rest, seen =>
    let b := row.binding
    let hit := eligible b r.kind (idKey r.id) action
    let step := Pure.dshBindingStep (!hit) b.hasCondition b.threw b.decision
    if step = "allow" then .allow else if step = "fail" then .failed else
      scan r action rest (if hit then seen.orElse (fun _ => some row.reason) else seen)

def Evaluation.passed : Evaluation → Bool
  | .allow => true
  | _ => false

theorem scan_agrees (r : Resource) (a : String) (rows : List Row) (seen : Option String) :
    (scan r a rows seen).passed = accessScan r.kind (idKey r.id) a (rows.map Row.binding) := by
  induction rows generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan,List.map_cons,accessScan]
    split <;> first | rfl | (split <;> first | rfl | apply ih)

/-- When evaluation exhausts its rules, the recorded reason is the first
    matching condition refusal, even if its reason is an empty string. -/
theorem first_condition_reason (r : Resource) (a : String) (rows : List Row) (seen why : Option String)
    (exhausted : scan r a rows seen = .refuse why) :
    why = seen.orElse (fun _ => (rows.find? (fun x => eligible x.binding r.kind (idKey r.id) a)).map Row.reason) := by
  induction rows generalizing seen with
  | nil => simpa [scan] using exhausted.symm
  | cons x xs ih =>
    simp only [scan] at exhausted
    split at exhausted
    · cases exhausted
    split at exhausted
    · cases exhausted
    have rest := ih _ exhausted
    cases h : eligible x.binding r.kind (idKey r.id) a <;> cases seen <;>
      simpa [h,List.find?] using rest

def fallback : Explanation → String
  | .absent => noAllow
  | .reason s => s
  | .failed _ => policyFailed

/-- none denotes permission to continue. The first resource without a grant
    ends this call, including failures that override a prior conditional refusal. -/
def check (rules : List Rule) (explain : Explanation) (a : String) : Nat → List Resource → Option String
  | _, [] => none
  | n, r :: rs =>
    match scan r a (rules.map (observe n r)) none with
    | .allow => check rules explain a (n+1) rs
    | .failed => some policyFailed
    | .refuse reason => some (reason.getD (fallback explain))

def refusalReason (e : Explanation) : Evaluation → Option String
  | .allow => none
  | .failed => some policyFailed
  | .refuse msg => some (msg.getD (fallback e))

/-- The first resource that failed determines the reported reason. Suffix
    rules and resources do not get to replace this decision. -/
theorem first_resource_reason (rules : List Rule) (e : Explanation) (a : String)
    (n : Nat) (rs : List Resource) (why : String) (stopped : check rules e a n rs = some why) :
    ∃ pre r post, rs = pre ++ r :: post ∧ check rules e a n pre = none ∧
      refusalReason e (scan r a (rules.map (observe (n + pre.length) r)) none) = some why := by
  induction rs generalizing n with
  | nil => simp [check] at stopped
  | cons r rs ih =>
    cases h : scan r a (rules.map (observe n r)) none with
    | allow =>
      simp [check,h] at stopped
      obtain ⟨pre,s,post,rfl,ok,whyAt⟩ := ih _ stopped
      exact ⟨r::pre,s,post,rfl,by simpa [check,h] using ok,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using whyAt⟩
    | failed => exact ⟨[],r,rs,rfl,rfl,by simpa [check,h,refusalReason] using stopped⟩
    | refuse reason => exact ⟨[],r,rs,rfl,rfl,by simpa [check,h,refusalReason] using stopped⟩

def policyResult (a : String) (rs : List Resource) : Policy → Option String
  | .absent => some noAllow
  | .failed _ => some policyFailed
  | .installed rules explain => check rules explain a 0 rs

def decision (owner : Bool) (a : String) (groups : IdGroups) (p : Policy) : Option String :=
  if owner then none else
  match callResources groups with
  | none => some invalid
  | some rs => if Pure.dshRemoteException false a then none else policyResult a rs p

def available : Policy → Bool
  | .installed .. => true
  | _ => false

def snapshot : Policy → Snapshot
  | .installed rules _ => fun n r => some ((rules.map (observe n r)).map Row.binding)
  | _ => fun _ _ => none

theorem checks_agree (rules : List Rule) (explain : Explanation) (a : String) (n : Nat) (rs : List Resource) :
    (check rules explain a n rs).isNone = resourceChecks (snapshot (.installed rules explain)) a n rs := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    have eq := scan_agrees r a (rules.map (observe n r)) none
    cases h : scan r a (rules.map (observe n r)) none <;>
      simp [h,Evaluation.passed] at eq <;>
      simp [check,h,resourceChecks,snapshot,← eq,ih]

theorem gate_agrees (owner : Bool) (a : String) (groups : IdGroups) (p : Policy) :
    (decision owner a groups p).isNone = gate owner a groups (available p) (snapshot p) := by
  cases owner with
  | true => simp [decision,gate]
  | false =>
    cases h : callResources groups with
    | none => simp [decision,gate,h]
    | some rs =>
      cases ex : Pure.dshRemoteException false a <;> cases p <;>
        simp [decision,gate,h,ex,policyResult,available,checks_agree]

/-- Same rpcFailure / fullResponse templates as the unary connection carrier. -/
def wire (id a reason : String) : AccountWire.Output :=
  AccountUnary.failed id (.remote code (message a reason) (details a reason))

def rejected (id : String) (owner : Bool) (a : String) (groups : IdGroups) (p : Policy) :=
  (decision owner a groups p).map (wire id a)

/-- Only the RPC id, action and selected reason reach the public denial
    body. Policy callbacks that intentionally return different reasons are observable. -/
theorem denial_wire (id a : String) (owner : Bool) (groups : IdGroups) (p : Policy) (out : AccountWire.Output) :
    rejected id owner a groups p = some out ↔
    ∃ reason, decision owner a groups p = some reason ∧ out = wire id a reason := by
  simp [rejected,eq_comm]

def publicReason (out : AccountWire.Output) : Option String := do
  let result ← (out.value.getObjVal? "result").toOption
  let err ← (result.getObjVal? "error").toOption
  let details ← (err.getObjVal? "details").toOption
  let why ← (details.getObjVal? "reason").toOption
  why.getStr?.toOption

theorem reason_visible (id a why : String) : publicReason (wire id a why) = some why := rfl

/-- Conditional noninterference and its converse for complete modeled HTTP
    denial bodies (JSON and ordered serialization), at fixed action and RPC id. -/
theorem same_refusal_iff (id a : String) (owner₁ owner₂ : Bool) (gs₁ gs₂ : IdGroups)
    (p₁ p₂ : Policy) (l r : String) (left : decision owner₁ a gs₁ p₁ = some l)
    (right : decision owner₂ a gs₂ p₂ = some r) :
    rejected id owner₁ a gs₁ p₁ = rejected id owner₂ a gs₂ p₂ ↔ l = r := by
  simp only [rejected,left,right,Option.map_some,Option.some.injEq]
  constructor
  · intro h
    have eq := congrArg publicReason h
    simpa only [reason_visible,Option.some.injEq] using eq
  · rintro rfl
    rfl

/-- Vary just the messages of thrown callbacks, keeping explicit policy
    reasons, rule order, action, arguments and resource observations fixed. -/
def changeRuleErrors (f : String → String) (rule : Rule) : Rule :=
  let changed (cb : Nat → Resource → Answer) (n : Nat) (r : Resource) : Answer :=
    match cb n r with
    | .failed err => .failed (f err)
    | other => other
  {rule with condition := rule.condition.map changed}

def changeExplainError (f : String → String) : Explanation → Explanation
  | .failed err => .failed (f err)
  | other => other

def changeErrors (f : String → String) : Policy → Policy
  | .absent => .absent
  | .failed err => .failed (f err)
  | .installed rules ex => .installed (rules.map (changeRuleErrors f)) (changeExplainError f ex)

private theorem observe_errors (f : String → String) (n : Nat) (r : Resource) (rule : Rule) :
    observe n r (changeRuleErrors f rule) = observe n r rule := by
  rcases rule with ⟨res,acts,_ | cb⟩
  · rfl
  · cases h : cb n r <;> simp [observe,changeRuleErrors,h]

private theorem check_errors (f : String → String) (rules : List Rule) (ex : Explanation)
    (a : String) (n : Nat) (rs : List Resource) :
    check (rules.map (changeRuleErrors f)) (changeExplainError f ex) a n rs = check rules ex a n rs := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih =>
    have rows : (rules.map (changeRuleErrors f)).map (observe n r) = rules.map (observe n r) := by
      simp [List.map_map,Function.comp_def,observe_errors]
    have explain : fallback (changeExplainError f ex) = fallback ex := by cases ex <;> rfl
    simp only [check,rows,explain,ih]

theorem callback_errors_private (f : String → String) (id a : String) (owner : Bool) (groups : IdGroups) (p : Policy) :
    rejected id owner a groups (changeErrors f p) = rejected id owner a groups p := by
  have unchanged (rs : List Resource) : policyResult a rs (changeErrors f p) = policyResult a rs p := by
    cases p <;> simp [policyResult,changeErrors,check_errors]
  simp only [rejected,decision,unchanged]

/-- After successful argument validation a denial blocks this gateway request
    before receiver/provider resolution for every host, unary or stream carrier. -/
theorem denied_no_entry (reg : DescriptorRegistry.State Definition) (src : String → Option Definition)
    (tables : HttpRouting.Tables) (x : HttpRouting.Access) (req : Request) (d : Definition)
    (vals : HttpRouting.Entries) (policy : Policy) (why : String) (host : Host) (stream : Bool)
    (mounted : DescriptorRegistry.resolve reg src req.endpoint = some d)
    (decoded : HttpRouting.validate d.schema req.raw = some vals)
    (avail : x.available req.peer (checked d x vals) = available policy)
    (rules : x.bindings req.peer (checked d x vals) = snapshot policy)
    (denied : decision (tables.role req.peer == "owner") d.schema.action (checked d x vals).groups policy = some why) :
    invocation reg src tables x req host stream = none := by
  have stop := gate_agrees (tables.role req.peer == "owner") d.schema.action (checked d x vals).groups policy
  rw [denied] at stop
  have blocked : allowed tables x req.peer (checked d x vals) = false := by
    unfold allowed
    rw [avail,rules]
    exact stop.symm
  cases h : invocation reg src tables x req host stream with
  | none => rfl
  | some prepared =>
    obtain ⟨sel,entry,_,_⟩ := (invocation_iff ..).1 h
    obtain ⟨_,other,v,registered,valid,passed,_⟩ := (admit_iff ..).1 entry
    rw [mounted] at registered
    cases registered
    rw [decoded] at valid
    cases valid
    simp [blocked] at passed

end HarnessSecurity.Refusal
