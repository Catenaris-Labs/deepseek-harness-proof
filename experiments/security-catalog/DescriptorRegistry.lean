import HttpRouting
import «DescriptorRegistryProgram.types»

namespace HarnessSecurity.DescriptorRegistry
open Pure

structure Descriptor (α : Type) where
  endpoint : String
  id : String
  value : α
  schemaOK : Bool

structure Entry (α : Type) where
  owner : Nat
  ticket : Nat
  descriptor : Descriptor α

structure State (α : Type) where
  entries : String → Option (Entry α) := fun _ => none
  ids : String → Option Nat := fun _ => none
  seen : String → Bool := fun _ => false
  nextTicket : Nat := 0

def put (m : String → β) (k : String) (v : β) := fun key => if key = k then v else m key

/-- Validate the whole contribution against the existing table and both
    batch-local sets. Schema validation is an explicit input for each row. -/
def valid (s : State α) : List String → List String → List (Descriptor α) → Bool
  | _,_,[] => true
  | eps,ids,d::ds =>
    d.schemaOK && !drEndpointConflict (eps.contains d.endpoint) (s.entries d.endpoint).isSome &&
    !drIdConflict (ids.contains d.id) (s.ids d.id).isSome &&
    valid s (d.endpoint::eps) (d.id::ids) ds

def add (owner : Nat) (s : State α) (d : Descriptor α) : State α :=
  ⟨put s.entries d.endpoint (some ⟨owner,s.nextTicket,d⟩),put s.ids d.id (some s.nextTicket),
   put s.seen d.endpoint true,s.nextTicket+1⟩

def remove (owner : Nat) (s : State α) (d : Descriptor α) : State α :=
  match s.entries d.endpoint with
  | none => s
  | some e => if e.owner ≠ owner then s else
    {s with
      entries := put s.entries d.endpoint none
      ids := if s.ids d.id = some e.ticket then put s.ids d.id none else s.ids}

inductive Action (α : Type)
  | register (owner : Nat) (ds : List (Descriptor α))
  | withdraw (owner : Nat) (ds : List (Descriptor α))

def step (s : State α) : Action α → State α
  | .register owner ds => if valid s [] [] ds then ds.foldl (add owner) s else s
  | .withdraw owner ds => ds.foldl (remove owner) s

def resolve (s : State α) (src : String → Option α) (ep : String) : Option α :=
  let here := s.entries ep
  let phase := drSelection here.isSome (s.seen ep)
  if phase = "strict" then here.map (fun e => e.descriptor.value)
  else if phase = "src" then src ep else none

theorem active_descriptor (s : State α) (src : String → Option α) (ep : String) (e : Entry α)
    (active : s.entries ep = some e) : resolve s src ep = some e.descriptor.value := by
  simp [resolve,active,drSelection]

theorem withdrawn_descriptor (s : State α) (src : String → Option α) (ep : String)
    (empty : s.entries ep = none) (known : s.seen ep = true) : resolve s src ep = none := by
  simp [resolve,empty,known,drSelection]

theorem first_lookup (s : State α) (src : String → Option α) (ep : String)
    (empty : s.entries ep = none) (fresh : s.seen ep = false) : resolve s src ep = src ep := by
  simp [resolve,empty,fresh,drSelection]

private theorem add_seen (s : State α) (owner : Nat) (ds : List (Descriptor α)) (ep : String) :
    (ds.foldl (add owner) s).seen ep = true ↔ s.seen ep = true ∨ ∃ d ∈ ds, d.endpoint = ep := by
  induction ds generalizing s with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : ep = d.endpoint
    · subst ep; simp [add,put]
    · simp [add,put,eq,Ne.symm eq]

private theorem remove_seen (owner : Nat) (s : State α) (d : Descriptor α) :
    (remove owner s d).seen = s.seen := by
  unfold remove
  split <;> try rfl
  split <;> rfl

private theorem withdrawals_seen (owner : Nat) (s : State α) (ds : List (Descriptor α)) :
    (ds.foldl (remove owner) s).seen = s.seen := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact (ih _).trans (remove_seen _ _ _)

def records (s : State α) (ep : String) : Action α → Prop
  | .register _ ds => valid s [] [] ds = true ∧ ∃ d ∈ ds, d.endpoint = ep
  | .withdraw _ _ => False

theorem seen_step (s : State α) (a : Action α) (ep : String) :
    (step s a).seen ep = true ↔ s.seen ep = true ∨ records s ep a := by
  cases a with
  | register owner ds =>
    cases ok : valid s [] [] ds <;> simp [step,records,ok,add_seen]
  | withdraw owner ds => simp [step,records,withdrawals_seen]

def registeredDuring (s : State α) (ep : String) : List (Action α) → Prop
  | [] => False
  | a :: rest => records s ep a ∨ registeredDuring (step s a) ep rest

theorem registration_history (s : State α) (es : List (Action α)) (ep : String) :
    (es.foldl step s).seen ep = true ↔ s.seen ep = true ∨ registeredDuring s ep es := by
  induction es generalizing s with
  | nil => simp [registeredDuring]
  | cons a es ih => rw [List.foldl_cons,ih,seen_step,registeredDuring,or_assoc]

theorem future_resolution (s : State α) (ep : String) (es : List (Action α))
    (known : s.seen ep = true) (src : String → Option α) :
    resolve (es.foldl step s) src ep = ((es.foldl step s).entries ep).map (fun e => e.descriptor.value) := by
  have seen := (registration_history s es ep).2 (Or.inl known)
  cases h : (es.foldl step s).entries ep with
  | none => exact withdrawn_descriptor _ _ _ h seen
  | some e => exact active_descriptor _ _ _ _ h

theorem stale_withdrawal (s : State α) (owner : Nat) (d : Descriptor α) (e : Entry α)
    (entry : s.entries d.endpoint = some e) (stale : e.owner ≠ owner) : remove owner s d = s := by
  simp [remove,entry,stale]

def access (s : State HttpRouting.Descriptor) (src : String → Option HttpRouting.Descriptor)
    (x : HttpRouting.Access) : HttpRouting.Access := {x with descriptor := resolve s src}

/-- A withdrawn strict endpoint cannot start receiver lookup even if the
    caller is owner, or reflection reports a replacement descriptor. -/
theorem withdrawn_stops_lookup (s : State HttpRouting.Descriptor) (ep : String)
    (empty : s.entries ep = none) (known : s.seen ep = true) (p : HttpRouting.Peer)
    (raw : Lean.Json) (src : String → Option HttpRouting.Descriptor) (t : HttpRouting.Tables) (x : HttpRouting.Access) :
    HttpRouting.lookupReached (some (.ordinary p ep raw)) t (access s src x) = false := by
  simp [HttpRouting.lookupReached,HttpRouting.passes,HttpRouting.Access.checkArgs,access,withdrawn_descriptor s src ep empty known]

theorem rejected_batch_unchanged (s : State α) (owner : Nat) (ds : List (Descriptor α))
    (failed : valid s [] [] ds = false) : step s (.register owner ds) = s := by
  simp [step,failed]

theorem current_owner_withdraws (s : State α) (d : Descriptor α) (e : Entry α)
    (live : s.entries d.endpoint = some e) :
    (remove e.owner s d).entries d.endpoint = none ∧ (remove e.owner s d).seen = s.seen := by
  simp [remove,live,put]

private theorem install_at (s : State α) (owner : Nat) (ds : List (Descriptor α)) (ep : String) :
    ((ds.foldl (add owner) s).entries ep).map (fun e => e.descriptor) =
      ds.foldl (fun prior d => if ep = d.endpoint then some d else prior)
        ((s.entries ep).map (fun e => e.descriptor)) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,List.foldl_cons,ih]
    by_cases hit : ep = d.endpoint <;> simp [add,put,hit]

theorem accepted_batch_entries (s : State α) (owner : Nat) (ds : List (Descriptor α)) (ep : String)
    (ok : valid s [] [] ds = true) :
    ((step s (.register owner ds)).entries ep).map (fun e => e.descriptor) =
      ds.foldl (fun prior d => if ep = d.endpoint then some d else prior)
        ((s.entries ep).map (fun e => e.descriptor)) := by
  simpa [step,ok] using install_at s owner ds ep

theorem active_checks_exact_descriptor (s : State HttpRouting.Descriptor) (ep : String)
    (e : Entry HttpRouting.Descriptor) (live : s.entries ep = some e)
    (src : String → Option HttpRouting.Descriptor) (x : HttpRouting.Access) (raw : Lean.Json) :
    (access s src x).checkArgs ep raw =
      (HttpRouting.validate e.descriptor.value raw).map (fun args =>
        ⟨e.descriptor.value.action,args,x.resources e.descriptor.value args⟩) := by
  simp [access,HttpRouting.Access.checkArgs,active_descriptor s src ep e live]
  cases HttpRouting.validate e.descriptor.value raw <;> rfl

end HarnessSecurity.DescriptorRegistry
