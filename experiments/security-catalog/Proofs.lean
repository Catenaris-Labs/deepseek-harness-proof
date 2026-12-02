import «SecurityProgram.types»

namespace HarnessSecurity
open Pure

/-- The registry treats a direct tool differently from deferred and code-mode tools. -/
theorem pi_callable_cases (e : String) (active : Bool) :
    piCallable e active = true ↔
    e = "codemode" ∨ e = "deferred" ∨ (e = "direct" ∧ active = true) := by
  simp [piCallable]

theorem pi_untrusted_project_settings :
    piSkipSettings "project" false = true := by decide

theorem dsh_binding_eligible (k i k' i' a : String) (actions : Array String) :
    dshSkipBinding (dshSameResource k i k' i') actions a = false ↔
    k = k' ∧ i = i' ∧ a ∈ actions := by
  simp [dshSkipBinding, dshSameResource, and_assoc]

theorem dsh_approval_grants_iff (p o : String) :
    dshAllowsReply (dshPolicyAnswer p o) = true ↔ p ≠ "never" ∧ o = "allowed-once" := by
  by_cases hp : p = "never"
  · simp [dshPolicyAnswer, dshAllowsReply, hp]
  · by_cases ho : o = "allowed-once"
    · simp [dshAllowsReply, dshPolicyAnswer, dshNormalAnswer, hp, ho]
    · unfold dshPolicyAnswer
      simp only [ite_eq_right hp, dshNormalAnswer]
      split <;> simp [dshAllowsReply, ho]

/-- One outstanding gateway event id. A delivery that actually settles the event
removes it synchronously. A fresh registration is a new lifetime. -/
structure Reply where
  delivered : Bool
  terminal : Bool

def settlements : List Reply → Bool → Nat
  | [], _ => 0
  | r :: rs, pending =>
    if dshIgnoreReply pending r.delivered || !r.terminal then settlements rs pending
    else 1 + settlements rs false

theorem dsh_reply_budget (rs : List Reply) (pending : Bool) :
    settlements rs pending ≤ (if pending then 1 else 0) := by
  induction rs generalizing pending with
  | nil => simp [settlements]
  | cons r rs ih =>
    cases pending <;> cases r with
    | mk d t =>
      cases d <;> cases t <;> simp [settlements, dshIgnoreReply] <;>
        first | exact ih true | exact ih false | have h := ih false; simp at h; omega

theorem dsh_approval_correlation (id : String) : dshAskPair id = #[id,id] := rfl

theorem dsh_no_permission_update (tag : String)
    (a : tag ≠ "permission/preset") (b : tag ≠ "sandbox/mode")
    (c : tag ≠ "approval/policy") (d : tag ≠ "session/end-seed") :
    dshChangedField tag = "" := by simp [dshChangedField,a,b,c,d]

theorem dsh_inherited_only_if_all (layers : Array Bool) :
    dshInherited layers = true ↔ ∀ b ∈ layers, b = true := Array.all_eq_true_iff_forall_mem

theorem dsh_layer_filter (ha a hd d : Bool) :
    dshRejectFilter ha a hd d = false ↔
    (ha = true → a = true) ∧ (hd = true → d = false) := by
  cases ha <;> cases a <;> cases hd <;> cases d <;> decide

theorem dsh_destination (actual deployment user password : String) :
    dshRefuseDestination actual deployment user password = false ↔
    actual = deployment ∧ user = "" ∧ password = "" := by
  simp [dshRefuseDestination]

theorem dsh_messages_redirect : dshRedirect = "error" := rfl

theorem pi_refresh_route : piTokenEndpoint = "https://auth.openai.com/api/accounts/oauth/token" ∧
    piRefreshPurpose = "refresh_token" := ⟨rfl,rfl⟩

structure Credential where
  key : String
  tag : String
  value : String

def metadata (f : String → String → String → Array String) (rs : List Credential)
    (secret : Credential → String) := rs.map (fun r => f r.key r.tag (secret r))

/-- Same public keys, tags and order. The two stores may differ at every payload. -/
theorem credential_list_noninterference (rs : List Credential) (s t : Credential → String) :
    metadata piReadOnlyInfo rs s = metadata piReadOnlyInfo rs t ∧
    metadata piStoredInfo rs s = metadata piStoredInfo rs t ∧
    metadata dshRecordInfo rs s = metadata dshRecordInfo rs t := ⟨rfl,rfl,rfl⟩

structure Entry where
  parent : String
  payload : String

/-- Leaf-first traversal; the empty key models an absent parent. Fuel bounds the
number of entries inspected, independently of how large the rest of the store is. -/
def ancestors (index : String → Option Entry) : Nat → String → List Entry
  | 0, _ => []
  | n+1, id =>
    if piFollowParent id then
      match index id with
      | none => []
      | some e => e :: ancestors index n e.parent
    else []

theorem pi_branch_noninterference (l r : String → Option Entry) (scope : String → Prop)
    (agree : ∀ k, scope k → l k = r k)
    (parents : ∀ k e, scope k → l k = some e → scope e.parent ∨ e.parent = "")
    (fuel : Nat) (id : String) (inside : scope id ∨ id = "") :
    (ancestors l fuel id).reverse = (ancestors r fuel id).reverse := by
  apply congrArg List.reverse
  induction fuel generalizing id with
  | zero => rfl
  | succ n ih =>
    rcases inside with h | rfl
    · simp only [ancestors]
      split
      · rw [← agree id h]
        cases he : l id with
        | none => rfl
        | some e => simp only; rw [ih e.parent (parents id e h he)]
      · rfl
    · simp [ancestors, piFollowParent]

/-- The session controller projects the access callback on each individual row.
Changing fields of hidden rows preserves both order and content of visible items. -/
def visibleItems (allows : Array String → Bool) (rows : List (String × String)) :=
  rows.filter (fun row => allows (dshSessionResource row.1))

theorem dsh_hidden_payloads (allows : Array String → Bool) (rows : List (String × String))
    (replace : String → String → String) :
    visibleItems allows (rows.map (fun row =>
      if allows (dshSessionResource row.1) then row else (row.1, replace row.1 row.2))) =
    visibleItems allows rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases h : allows (dshSessionResource row.1) <;>
      simpa [visibleItems, h] using ih

theorem pi_result_attribution (ids : List String) :
    ids.map piResultId = ids ∧ ids.map piEndId = ids := by
  induction ids with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ⟨congrArg (x :: ·) ih.1, congrArg (x :: ·) ih.2⟩

theorem pi_batch_start_order :
    piSerialOrder = #["emitStart","dispatch"] ∧ piParallelOrder = piSerialOrder := ⟨rfl,rfl⟩

theorem dsh_batch_start_order :
    dshSlotOrder = #["start","prepare","dispatch"] ∧ dshStartTag = "tool/call" := ⟨rfl,rfl⟩

theorem pi_missing_report :
    piMissingText = "No result provided" ∧ piMissingError = true := ⟨rfl,rfl⟩

theorem dsh_repair_evidence (started : Bool) :
    (dshRepairCode started = "TOOL_OUTCOME_UNKNOWN" ↔ started = true) ∧
    (dshRepairCode started = "TOOL_NOT_STARTED" ↔ started = false) := by
  cases started <;> decide

theorem dsh_child_cannot_approve (answer : String) :
    dshAllowsReply (dshPolicyAnswer (dshChildApproval true) answer) = false := by rfl

theorem dsh_candidate_kind (order accepts : Array String) (k : String) :
    k ∈ dshAcceptedKinds order accepts ↔ k ∈ order ∧ k ∈ accepts := by
  simp [dshAcceptedKinds]

theorem dsh_preview_threshold (size prefixEnd : Int) :
    dshPreviewVisible size prefixEnd = true ↔ prefixEnd + 5 + 8 + 4 ≤ size := by
  simp only [dshPreviewVisible, decide_eq_true_eq]
  omega

/-- Strings already split into Unicode code points, matching Array.from. The
caller supplies the offset after the first provider separator, or zero. -/
def masked (chars : List Char) (prefixEnd : Nat) : List Char :=
  if dshPreviewVisible chars.length prefixEnd then
    chars.take (prefixEnd + 5) ++ List.replicate (chars.length - prefixEnd - 9) '•' ++
      chars.drop (chars.length - 4)
  else List.replicate chars.length '•'

theorem dsh_short_key_redacted (chars : List Char) (prefixEnd : Nat)
    (short : (chars.length : Int) < (prefixEnd : Int) + 17) :
    masked chars prefixEnd = List.replicate chars.length '•' := by
  have h : dshPreviewVisible chars.length prefixEnd = false := by
    cases hv : dshPreviewVisible chars.length prefixEnd with
    | false => rfl
    | true => have ht := (dsh_preview_threshold _ _).mp hv; omega
  simp [masked,h]

theorem dsh_masked_middle_private (a b : List Char) (prefixEnd : Nat)
    (size : a.length = b.length)
    (publicHead : a.take (prefixEnd + 5) = b.take (prefixEnd + 5))
    (suffix : a.drop (a.length - 4) = b.drop (b.length - 4)) :
    masked a prefixEnd = masked b prefixEnd := by
  unfold masked
  rw [suffix, size, publicHead]

structure Binding where
  kind : String
  id : String
  actions : Array String
  hasCondition : Bool
  threw : Bool
  decision : String

def eligible (b : Binding) (k i a : String) :=
  !dshSkipBinding (dshSameResource b.kind b.id k i) b.actions a

def accessScan (k i a : String) : List Binding → Bool
  | [] => false
  | b :: bs =>
    let step := dshBindingStep (!(eligible b k i a)) b.hasCondition b.threw b.decision
    if step = "allow" then true else if step = "fail" then false else accessScan k i a bs

theorem dsh_access_has_grant (k i a : String) (bs : List Binding)
    (accepted : accessScan k i a bs = true) :
    ∃ b ∈ bs, b.kind = k ∧ b.id = i ∧ a ∈ b.actions ∧
      (b.hasCondition = false ∨ (b.threw = false ∧ b.decision = "allow")) := by
  induction bs with
  | nil => simp [accessScan] at accepted
  | cons b bs ih =>
    simp only [accessScan] at accepted
    split at accepted
    next h =>
      cases g : dshSkipBinding (dshSameResource b.kind b.id k i) b.actions a with
      | true => simp [eligible,g,dshBindingStep] at h
      | false =>
        obtain ⟨hk,hi,ha⟩ := (dsh_binding_eligible _ _ _ _ _ _).mp g
        refine ⟨b,by simp,hk,hi,ha,?_⟩
        cases hc : b.hasCondition <;> cases ht : b.threw <;>
          simp_all [eligible,dshBindingStep]
    next =>
      split at accepted
      · contradiction
      · obtain ⟨w,hw,rest⟩ := ih accepted
        exact ⟨w,List.mem_cons_of_mem b hw,rest⟩

/-- The batch's journal sequence is a per-occurrence identifier. Even equal
public call ids leave distinct references when the starts have distinct seqs. -/
theorem dsh_result_occurrences (seq : Nat → Int) (unique : Function.Injective seq) (i j : Nat) :
    dshResultSources (seq i) = dshResultSources (seq j) ↔ i = j := by
  constructor
  · intro h
    exact unique (by simpa [dshResultSources] using h)
  · rintro rfl
    rfl

theorem pi_stock_trust_has_authority (saved d ui selected trust : Bool) :
    piStockTrust saved d ui selected trust = true ↔
    (saved = true ∧ d = true) ∨
      (saved = false ∧ ui = true ∧ selected = true ∧ trust = true) := by
  cases saved <;> cases d <;> cases ui <;> cases selected <;> cases trust <;> decide

theorem pi_missing_iff_absent (id : String) (existing : Array String) :
    piReportMissing id existing = true ↔ id ∉ existing := by simp [piReportMissing]

end HarnessSecurity
