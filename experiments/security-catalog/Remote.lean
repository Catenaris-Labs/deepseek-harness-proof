import Proofs

namespace HarnessSecurity.Remote
open HarnessSecurity Pure

/-- Id absence on the global resource is distinct from any string value. -/
structure Resource where
  kind : String
  id : Option String
  deriving DecidableEq, Repr

def idKey : Option String → String
  | none => ""
  | some s => "id:" ++ s

theorem idKey_injective : Function.Injective idKey := by
  intro a b h
  cases a <;> cases b <;> simp_all [idKey]

def global : Resource := ⟨"global",none⟩
def session (id : String) : Resource := ⟨"session",some id⟩

/-- Each entry is the chosen source for a resource kind after the source
precedence rules. None represents an invalid reader result. Some [] represents
absence. An explicit list supplied by a reader has already passed read(). -/
abbrev IdGroups := List (String × Option (List (Option String)))

def collectGroups : IdGroups → Option (List Resource)
  | [] => some []
  | (k, ids) :: rest => do
    let values ← ids
    let here ← values.mapM (fun id => do
      let s ← id
      if s.isEmpty then none else some (⟨k,some s⟩ : Resource))
    let tail ← collectGroups rest
    return here ++ tail

def callResources (groups : IdGroups) : Option (List Resource) := do
  let rs ← collectGroups groups
  return if rs.isEmpty then [global] else rs

theorem call_resources_nonempty (gs : IdGroups) (rs : List Resource)
    (ok : callResources gs = some rs) : rs ≠ [] := by
  unfold callResources at ok
  cases h : collectGroups gs with
  | none => simp [h] at ok
  | some xs => cases xs <;> simp [h] at ok <;> subst rs <;> simp

/-- The complete ordered authorization specification. Rules before the first
grant may be unrelated or decline. A throwing matching condition cuts off
later grants. Approval concerns the action and resource of this invocation. -/
def matchesResource (b : Binding) (r : Resource) (action : String) : Prop :=
  b.kind = r.kind ∧ b.id = idKey r.id ∧ action ∈ b.actions

def matchesGrant (b : Binding) (r : Resource) (action : String) : Prop :=
  matchesResource b r action ∧
  (b.hasCondition = false ∨ (b.threw = false ∧ b.decision = "allow"))

def continues (b : Binding) (r : Resource) (action : String) : Prop :=
  ¬ matchesResource b r action ∨
  (b.hasCondition = true ∧ b.threw = false ∧ b.decision ≠ "allow")

def authorized (bs : List Binding) (r : Resource) (a : String) : Prop :=
  ∃ pre b tail, bs = pre ++ b :: tail ∧ (∀ x ∈ pre, continues x r a) ∧ matchesGrant b r a

private theorem auth_cons (b : Binding) (bs : List Binding) (r : Resource) (a : String) :
    authorized (b :: bs) r a ↔ matchesGrant b r a ∨ (continues b r a ∧ authorized bs r a) := by
  constructor
  · rintro ⟨pre,w,t,e,h,g⟩
    cases pre with
    | nil => cases e; exact Or.inl g
    | cons x xs =>
      cases e
      exact Or.inr ⟨h b (by simp), xs,w,t,rfl,fun y hy => h y (by simp [hy]),g⟩
  · rintro (g | ⟨c,pre,w,t,e,h,g⟩)
    · exact ⟨[],b,bs,rfl,by simp,g⟩
    · exact ⟨b :: pre,w,t,by simp [e],by simpa using And.intro c h,g⟩

private theorem scan_step (b : Binding) (bs : List Binding) (r : Resource) (a : String) :
    accessScan r.kind (idKey r.id) a (b :: bs) = true ↔ matchesGrant b r a ∨
      (continues b r a ∧ accessScan r.kind (idKey r.id) a bs = true) := by
  rw [accessScan]
  unfold matchesGrant continues eligible
  by_cases valid : dshSkipBinding (dshSameResource b.kind b.id r.kind (idKey r.id)) b.actions a = false
  · have m : matchesResource b r a := (dsh_binding_eligible _ _ _ _ _ _).mp valid
    simp only [valid, m, true_and, not_true_eq_false, false_or]
    cases hc : b.hasCondition <;> cases ht : b.threw <;> by_cases d : b.decision = "allow" <;>
      simp_all [dshBindingStep]
  · have m : ¬ matchesResource b r a := mt (dsh_binding_eligible _ _ _ _ _ _).mpr valid
    cases skip : dshSkipBinding (dshSameResource b.kind b.id r.kind (idKey r.id)) b.actions a <;>
      simp_all [dshBindingStep]


theorem scan_iff_authorized (bs : List Binding) (r : Resource) (action : String) :
    accessScan r.kind (idKey r.id) action bs = true ↔ authorized bs r action := by
  induction bs with
  | nil => simp [accessScan,authorized]
  | cons b bs ih => rw [scan_step,auth_cons,ih]

/-- cond responses are associated with the check that actually read them:
even repeated lookups of one row may observe different policy generations. -/
abbrev Snapshot := Nat → Resource → Option (List Binding)

def resourceChecks (atCheck : Snapshot) (a : String) : Nat → List Resource → Bool
  | _, [] => true
  | n, r :: rs =>
    ((atCheck n r).any (accessScan r.kind (idKey r.id) a)) && resourceChecks atCheck a (n+1) rs

def permittedAt (atCheck : Snapshot) (a : String) (n : Nat) (r : Resource) : Prop :=
  ∃ bs, atCheck n r = some bs ∧ authorized bs r a

theorem all_resources_iff (atCheck : Snapshot) (a : String) (n : Nat) (rs : List Resource) :
    resourceChecks atCheck a n rs = true ↔
    ∀ i r, rs[i]? = some r → permittedAt atCheck a (n+i) r := by
  induction rs generalizing n with
  | nil => simp [resourceChecks]
  | cons r rs ih =>
    have one : (atCheck n r).any (accessScan r.kind (idKey r.id) a) = true ↔ permittedAt atCheck a n r := by
      cases h : atCheck n r <;> simp [permittedAt,h,scan_iff_authorized]
    simp only [resourceChecks,Bool.and_eq_true,one,ih]
    constructor
    · rintro ⟨first,rest⟩ (_ | i) x h
      · simp at h; subst x; simpa using first
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rest i x h
    · intro h
      exact ⟨by simpa using h 0 r (by simp),fun i x hx => by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (i+1) x hx⟩

/-- Returns passage through the authorization boundary before receiver lookup.
'available' records successful policy lookup and the one bindings() call.
Owner calls skip resource resolution. The snapshot-follow exception still
requires valid gateway resources for a non-owner. -/
def gate (owner : Bool) (action : String) (groups : IdGroups) (available : Bool) (snap : Snapshot) :=
  owner || (callResources groups).any (fun rs =>
    dshRemoteException owner action || (available && resourceChecks snap action 0 rs))

theorem gateway_iff (owner : Bool) (a : String) (gs : IdGroups) (available : Bool) (snap : Snapshot) :
    gate owner a gs available snap = true ↔ owner = true ∨
      ∃ rs, callResources gs = some rs ∧ (a = "remoteAccess/follow" ∨
        (available = true ∧ ∀ i r, rs[i]? = some r → permittedAt snap a i r)) := by
  cases h : callResources gs <;> cases owner <;>
    simp [gate,h,dshRemoteException,all_resources_iff]

structure Row (α : Type) where
  id : String
  payload : α
  deriving Repr, DecidableEq

def items (inCall nonOwner : Bool) (snap : Snapshot) (a : String) : Nat → List (Row α) → List (Row α)
  | _, [] => []
  | n, row :: rows =>
    let r := session row.id
    let keep := dshRowBypass inCall nonOwner || (snap n r).any (accessScan r.kind (idKey r.id) a)
    if keep then row :: items inCall nonOwner snap a (n+1) rows
    else items inCall nonOwner snap a (n+1) rows

/-- Specification enumerates original positions before filtering, so a policy
change or duplicate id cannot accidentally change a later row's check index. -/
noncomputable def disclosed (snap : Snapshot) (a : String) (n : Nat) (rows : List (Row α)) : List (Row α) :=
  (rows.zipIdx n).filterMap (fun (row,i) =>
    @ite _ (permittedAt snap a i (session row.id)) (Classical.propDecidable _) (some row) none)

theorem items_exact (snap : Snapshot) (a : String) (n : Nat) (rows : List (Row α)) :
    items true true snap a n rows = disclosed snap a n rows := by
  classical
  induction rows generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have one : (snap n (session x.id)).any (accessScan (session x.id).kind (idKey (session x.id).id) a) = true ↔
        permittedAt snap a n (session x.id) := by
      cases h : snap n (session x.id) <;> simp [permittedAt,h,scan_iff_authorized]
    by_cases h : permittedAt snap a n (session x.id)
    · have yes := one.mpr h
      simp [items,disclosed,dshRowBypass,yes,h,ih]
    · have no := mt one.mp h
      simp [items,disclosed,dshRowBypass,no,h,ih]

/-- The search controller spreads the search result and overwrites only items. -/
def searchHasMore (beforeFilter : Bool) := beforeFilter

def searchReply (owner : Bool) (a : String) (gs : IdGroups) (available : Bool)
    (gateSnap rowSnap : Snapshot) (candidates : List (Row α)) (more : Bool) :
    Option (List (Row α) × Bool) :=
  if gate owner a gs available gateSnap then
    some (items true (!owner) rowSnap a 0 candidates, searchHasMore more)
  else none

theorem remote_search_response_iff (a : String) (gs : IdGroups) (available : Bool)
    (gateSnap rowSnap : Snapshot) (candidates visible : List (Row α)) (inputMore publicMore : Bool) :
    searchReply false a gs available gateSnap rowSnap candidates inputMore = some (visible,publicMore) ↔
    (∃ rs, callResources gs = some rs ∧ (a = "remoteAccess/follow" ∨
      (available = true ∧ ∀ i r, rs[i]? = some r → permittedAt gateSnap a i r))) ∧
      disclosed rowSnap a 0 candidates = visible ∧ inputMore = publicMore := by
  have pass := gateway_iff false a gs available gateSnap
  simp only [Bool.false_eq_true, false_or] at pass
  rw [← pass]
  cases h : gate false a gs available gateSnap <;>
    simp [searchReply,h,searchHasMore,items_exact]

theorem search_reply_observations (a : String) (gs : IdGroups) (available : Bool)
    (gateSnap s t : Snapshot) (xs ys : List (Row α)) (m n : Bool)
    (pass : gate false a gs available gateSnap = true) :
    searchReply false a gs available gateSnap s xs m = searchReply false a gs available gateSnap t ys n ↔
      disclosed s a 0 xs = disclosed t a 0 ys ∧ m = n := by
  simp [searchReply,pass,searchHasMore,items_exact]

end HarnessSecurity.Remote
