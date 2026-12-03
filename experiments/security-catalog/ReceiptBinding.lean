import RawUpload
import «ReceiptBindingProgram.types»

namespace HarnessSecurity.ReceiptBinding
open Pure

structure Attachment where
  saved : Nat
  imageBytes : Option Nat
  deriving DecidableEq

inductive Part where
  | plain (tag value : String)
  | file (receipt : String)
  deriving DecidableEq

inductive Resolved where
  | plain (tag value : String)
  | stored (a : Attachment)
  deriving DecidableEq

abbrev Snapshot := List (Nat × Option String)

structure State where
  index : String → Option Nat := fun _ => none
  objects : Nat → Option Attachment := fun _ => none
  request : Nat → Option String := fun _ => none
  guards : Nat → Option Snapshot := fun _ => none
  nextObject : Nat := 0
  nextGuard : Nat := 0

def put [DecidableEq κ] (f : κ → β) (k : κ) (v : β) := fun i => if i = k then v else f i

def stage (s : State) (id : String) (a : Attachment) : State := {s with
  index := put s.index id (some s.nextObject)
  objects := put s.objects s.nextObject (some a)
  request := put s.request s.nextObject none
  nextObject := s.nextObject+1}

def resolve (s : State) (id : String) := (s.index id).bind s.objects

def one (s : State) : Part → Option Resolved
  | .file id => (resolve s id).map Resolved.stored
  | .plain tag v => if rbPassthrough tag then some (.plain tag v) else none

def receiptIds (parts : List Part) :=
  (parts.filterMap (fun p => match p with | .file id => some id | _ => none)).eraseDups

def expand (s : State) (parts : List Part) := do
  let content ← parts.mapM (one s)
  return (content,receiptIds parts)

def setRequest (s : State) (tickets : List Nat) (id : String) (k : Nat) :=
  if k ∈ tickets then some id else s.request k

def bind (s : State) (ids : List String) (id : String) : Option State := do
  let tickets ← ids.mapM s.index
  let snap := tickets.map (fun k => (k,s.request k))
  return {s with request := setRequest s tickets id, guards := put s.guards s.nextGuard (some snap),
                 nextGuard := s.nextGuard+1}

def restore (snap : Snapshot) (owners : Nat → Option String) (k : Nat) :=
  ((snap.reverse.find? (fun pair => pair.1 == k)).map Prod.snd).getD (owners k)

def settle (s : State) (token : Nat) (commit : Bool) :=
  match s.guards token with
  | none => s
  | some snap => {s with guards := put s.guards token none,
                         request := if commit then s.request else restore snap s.request}

def retire (s : State) (id : String) : State := {s with index := fun key => do
  let k ← s.index key
  if rbRetireMatch (s.request k).isSome ((s.request k).getD "") id then none else some k}

inductive Action where
  | stage (id : String) (a : Attachment)
  | bind (ids : List String) (rid : String)
  | settle (token : Nat) (commit : Bool)
  | remove (rid : String)
  | event (tag source : String) (hasId : Bool) (idKind rid : String)
  | disposeSession

def step (s : State) : Action → State
  | .stage id a => stage s id a
  | .bind ids rid => (bind s ids rid).getD s
  | .settle token commit => settle s token commit
  | .remove id => retire s id
  | .event tag source hasId idKind rid =>
    if rbSkipEvent tag source hasId || !rbStringId idKind then s else retire s rid
  | .disposeSession => {s with index := fun _ => none}

abbrev World := Nat → State
def update (w : World) (input : Nat × Action) := put w input.1 (step (w input.1) input.2)
def localActions (session : Nat) (es : List (Nat × Action)) :=
  es.filterMap (fun e => if e.1 = session then some e.2 else none)

theorem session_projection (w : World) (session : Nat) (es : List (Nat × Action)) :
    (es.foldl update w) session = (localActions session es).foldl step (w session) := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    by_cases same : e.1 = session
    · simp [localActions,update,put,same]
    · simp [localActions,update,put,same,Ne.symm same]

theorem prompt_isolation (w v : World) (session : Nat) (xs ys : List (Nat × Action)) (parts : List Part)
    (same : w session = v session) (events : localActions session xs = localActions session ys) :
    expand ((xs.foldl update w) session) parts = expand ((ys.foldl update v) session) parts := by
  rw [session_projection,session_projection,events,same]

theorem uploaded_receipt_resolves (w : World) (r : RawUpload.Receipt) :
    resolve (update w (r.session,.stage r.id ⟨r.saved,r.imageBytes⟩) r.session) r.id =
      some ⟨r.saved,r.imageBytes⟩ := by simp [resolve,update,put,step,stage]

theorem bind_iff (s : State) (ids : List String) (rid : String) :
    (bind s ids rid).isSome = true ↔ ∀ id ∈ ids, (s.index id).isSome = true := by
  simp [bind]
  induction ids with
  | nil => simp
  | cons id ids ih => cases h : s.index id <;> cases ht : ids.mapM s.index <;> simp_all [List.mapM_cons]

theorem failed_bind_unchanged (s : State) (ids : List String) (rid missing : String)
    (member : missing ∈ ids) (gone : s.index missing = none) :
    step s (.bind ids rid) = s := by
  cases hb : bind s ids rid with
  | none => simp [step,hb]
  | some val =>
    have h := (bind_iff s ids rid).1 (by simp [hb]) missing member
    simp [gone] at h

theorem settle_once (s : State) (token : Nat) (first second : Bool) :
    settle (settle s token first) token second = settle s token first := by
  cases h : s.guards token <;> simp [settle,h,put]

theorem settle_keeps_lookup (s : State) (token : Nat) (commit : Bool) (id : String) :
    resolve (settle s token commit) id = resolve s id := by
  cases h : s.guards token <;> simp [resolve,settle,h]

theorem retirement_iff (s : State) (id rid : String) (k : Nat) :
    (retire s rid).index id = some k ↔ s.index id = some k ∧ s.request k ≠ some rid := by
  cases h : s.index id with
  | none => simp [retire,h]
  | some t =>
    cases ho : s.request t <;> simp [retire,h,ho,rbRetireMatch] <;> grind

private theorem saved_owner (tickets : List Nat) (owners : Nat → Option String) (k : Nat) (rid : String) :
    restore (tickets.map (fun t => (t,owners t))) (fun i => if i ∈ tickets then some rid else owners i) k = owners k := by
  unfold restore
  cases found : ((tickets.map (fun t => (t,owners t))).reverse.find? (fun pair => pair.1 == k)) with
  | some pair =>
    have member := List.mem_of_find?_eq_some found
    have key := List.find?_some found
    simp at member key
    obtain ⟨t,_,eq⟩ := member
    subst pair
    simp_all
  | none =>
    have miss := List.find?_eq_none.mp found
    by_cases hit : k ∈ tickets
    · have m : (k,owners k) ∈ (tickets.map (fun t => (t,owners t))).reverse := by simp [hit]
      have := miss _ m
      simp at this
    · simp [hit]

theorem synchronous_rollback (s bound : State) (ids : List String) (rid : String)
    (ok : bind s ids rid = some bound) :
    (settle bound s.nextGuard false).request = s.request := by
  cases hs : ids.mapM s.index with
  | none => simp [bind,hs] at ok
  | some tickets =>
    simp [bind,hs] at ok
    subst bound
    funext k
    simp [settle,put]
    unfold setRequest
    exact saved_owner tickets s.request k rid

structure Inputs (α : Type) where
  duplicateAtEntry : Bool
  duplicateInAdmission : Bool
  acceptsImages : Bool
  admitContent : List Resolved → Option (List α)
  duplicateAfterContent : Bool
  messageOK : Bool
  liveAgent : Bool
  duplicateInCatch : Bool
  /-- Synchronous steer/followup may notify the Session before returning. -/
  send : List α → State → State × Bool

structure Result (α : Type) where
  accepted : Bool
  attempted : Option (List α)
  ledger : State

def hasImage (parts : List Resolved) := parts.any fun p => match p with
  | .plain tag _ => tag == "image"
  | .stored a => a.imageBytes.isSome

/-- Nonempty prompt. before is the receipt table at content resolution;
    now is the same Session's table when delivery binds the distinct IDs. -/
def admit (before now : State) (parts : List Part) (rid : String) (env : Inputs α) : Result α := Id.run do
  let ack : Result α := ⟨true,none,now⟩
  let failed : Result α := ⟨env.duplicateInCatch,none,now⟩
  if env.duplicateAtEntry then return ack
  let some (resolved,ids) := expand before parts | return ⟨false,none,now⟩
  if env.duplicateInAdmission then return ack
  if hasImage resolved && !env.acceptsImages then return failed
  let some content := env.admitContent resolved | return failed
  if env.duplicateAfterContent then return ack
  if !env.messageOK || !env.liveAgent then return failed
  let some bound := bind now ids rid | return failed
  let (after,ok) := env.send content bound
  return ⟨ok || env.duplicateInCatch,some content,settle after now.nextGuard ok⟩

theorem delivery_evidence (before now : State) (parts : List Part) (rid : String) (env : Inputs α)
    (content : List α) (ran : (admit before now parts rid env).attempted = some content) :
    env.liveAgent = true ∧ ∃ resolved ids bound, expand before parts = some (resolved,ids) ∧
      env.admitContent resolved = some content ∧ bind now ids rid = some bound ∧
      (∀ id ∈ ids, (now.index id).isSome = true) ∧
      (admit before now parts rid env).ledger = settle (env.send content bound).1 now.nextGuard (env.send content bound).2 := by
  unfold admit at ran ⊢
  dsimp only [Id.run] at ran ⊢
  split at ran <;> simp_all
  split at ran <;> simp_all
  split at ran <;> simp_all
  split at ran <;> simp_all
  split at ran <;> simp_all
  split at ran <;> simp_all
  split at ran <;> simp_all
  split at ran <;> simp_all
  rename_i bound binding
  have present := (bind_iff ..).1 (Option.isSome_of_eq_some binding)
  change some _ = some content at ran
  have eq := Option.some.inj ran
  subst content
  simp_all
  split
  · grind
  · rfl

theorem expanded_position (s : State) (parts : List Part) (out : List Resolved) (ids : List String)
    (expanded : expand s parts = some (out,ids)) :
    ids = receiptIds parts ∧ parts.length = out.length ∧
      ∀ (i : Nat) (id : String), parts[i]? = some (.file id) →
        ∃ a, resolve s id = some a ∧ out[i]? = some (.stored a) := by
  cases m : parts.mapM (one s) with
  | none => simp [expand,m] at expanded
  | some ys =>
    simp [expand,m] at expanded
    obtain ⟨outEq,idsEq⟩ := expanded
    subst ys
    subst ids
    refine ⟨rfl,?_⟩
    induction parts generalizing out with
    | nil =>
      change some [] = some out at m
      cases m
      simp
    | cons h rest ih =>
      cases hd : one s h with
      | none => simp [List.mapM_cons,hd] at m
      | some y =>
        cases ht : rest.mapM (one s) with
        | none => simp [List.mapM_cons,hd,ht] at m
        | some tail =>
          simp [List.mapM_cons,hd,ht] at m
          subst out
          obtain ⟨len,pos⟩ := ih _ ht
          refine ⟨by simp [len],?_⟩
          intro i id item
          cases i with
          | zero =>
            simp at item
            subst h
            cases found : resolve s id <;> simp_all [one]
          | succ j => exact pos j id (by simpa using item)

theorem rollback_unreferenced (s : State) (token : Nat) (snap : Snapshot) (k : Nat)
    (guardLive : s.guards token = some snap) (unreferenced : ∀ pair ∈ snap, pair.1 ≠ k) :
    (settle s token false).request k = s.request k := by
  have miss : snap.reverse.find? (fun p => p.1 == k) = none := by
    apply List.find?_eq_none.mpr
    simpa using unreferenced
  simp [settle,guardLive,restore,miss]

theorem committed_request (s bound : State) (ids : List String) (rid id : String) (k : Nat)
    (ok : bind s ids rid = some bound) (member : id ∈ ids) (ticket : s.index id = some k) :
    (settle bound s.nextGuard true).request k = some rid := by
  cases hs : ids.mapM s.index with
  | none => simp [bind,hs] at ok
  | some ts =>
    simp [bind,hs] at ok
    subst bound
    have hit : k ∈ ts := by
      clear rid
      induction ids generalizing ts with
      | nil => simp at member
      | cons h rest ih =>
        cases head : s.index h with
        | none => simp [List.mapM_cons,head] at hs
        | some v =>
          cases tail : rest.mapM s.index with
          | none => simp [List.mapM_cons,head,tail] at hs
          | some vs =>
            simp [List.mapM_cons,head,tail] at hs
            subst ts
            rcases List.mem_cons.mp member with eq | later
            · subst h; simp_all
            · exact List.mem_cons_of_mem _ (ih later _ tail)
    simp [settle,put,setRequest,hit]

theorem post_bind_failure_cannot_reinsert (before : State) (token : Nat) (id : String)
    (absent : before.index id = none) :
    resolve (settle before token false) id = none := by
  rw [settle_keeps_lookup]
  simp [resolve,absent]

theorem receipt_id_iff (parts : List Part) (id : String) :
    id ∈ receiptIds parts ↔ Part.file id ∈ parts := by
  unfold receiptIds
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,eq⟩
    cases p with
    | plain tag value => simp at eq
    | file key => simp at eq; subst key; exact hp
  · intro h
    exact ⟨.file id,h,rfl⟩

theorem attempted_attachment_origin (before now : State) (parts : List Part) (rid : String)
    (env : Inputs α) (content : List α) (i : Nat) (id : String)
    (ran : (admit before now parts rid env).attempted = some content)
    (indexed : parts[i]? = some (.file id)) :
    ∃ resolved a, resolve before id = some a ∧ resolved[i]? = some (.stored a) ∧
      env.admitContent resolved = some content ∧ (now.index id).isSome = true := by
  obtain ⟨_,resolved,ids,_,exp,admitted,_,present,_⟩ := delivery_evidence _ _ _ _ _ _ ran
  obtain ⟨idsEq,_,pos⟩ := expanded_position _ _ _ _ exp
  obtain ⟨a,lookup,slot⟩ := pos i id indexed
  refine ⟨resolved,a,lookup,slot,admitted,present id ?_⟩
  rw [idsEq,receipt_id_iff]
  exact List.mem_of_getElem? indexed

theorem duplicate_at_entry (before now : State) (parts : List Part) (rid : String)
    (env : Inputs α) (early : env.duplicateAtEntry = true) :
    admit before now parts rid env = ⟨true,none,now⟩ := by
  simp [admit,early]

end HarnessSecurity.ReceiptBinding
