import ToolScope
import StepAdmission
import «DelegationPresetProgram.types»

namespace HarnessSecurity.DelegationPreset
open Pure

structure Config where
  fallback : Option String := none
  choices : Option (List String) := none
  deriving Repr, DecidableEq

inductive Input | omitted | text (id : String) | other deriving Repr, DecidableEq
inductive Selection | inherit | named (id : String) | disabled | refused deriving Repr, DecidableEq

def select (cfg : Config) (input : Input) : Selection :=
  match input with
  | .omitted => (cfg.fallback.map Selection.named).getD .inherit
  | val =>
    match cfg.choices with
    | none => .disabled
    | some ids =>
      match val with
      | .text id => if dpRejectId true (ids.contains id) then .refused else .named id
      | _ => .refused

theorem named_authority (cfg : Config) (input : Input) (id : String) :
    select cfg input = .named id ↔
      (input = .omitted ∧ cfg.fallback = some id) ∨ (input = .text id ∧ ∃ ids, cfg.choices = some ids ∧ id ∈ ids) := by
  rcases cfg with ⟨f,ch⟩
  cases input <;> cases f <;> cases ch <;> simp [select,dpRejectId,ite_eq_iff] <;> aesop

theorem stock_selection (input : Input) : select {} input = (if input = .omitted then .inherit else .disabled) := by
  cases input <;> rfl

structure Checks where
  /-- Identities are object identities; equal public names do not suffice. -/
  parent : Nat
  liveParent : Option Nat
  selectedProvider : Nat
  atPrepare : Option Nat
  capable : Bool
  inherits : Bool
  otherChecks : Bool := true

/-- The stock local-provider branch through the model tool, service and
    manager's delayed prepare callback. All other successful route, depth,
    schema, cancellation and startup checks are represented by otherChecks. -/
def admitted (cfg : Config) (input : Input) (c : Checks) : Option Selection := Id.run do
  if !c.otherChecks || dpRejectProvider (cfg.fallback.isSome || cfg.choices.isSome) c.capable c.inherits then return none
  let picked := select cfg input
  if picked = .disabled ∨ picked = .refused then return none
  let named := match picked with | .named _ => true | _ => false
  if dpRejectRequested named c.capable c.inherits then return none
  if c.liveParent != some c.parent || c.atPrepare != some c.selectedProvider then return none
  return some picked

theorem admitted_evidence (cfg : Config) (input : Input) (c : Checks) (out : Selection)
    (ok : admitted cfg input c = some out) :
    c.liveParent = some c.parent ∧ c.atPrepare = some c.selectedProvider ∧ out = select cfg input ∧
      (∀ id, out = .named id → c.capable = true ∧ c.inherits = false) := by
  unfold admitted at ok
  simp only [Id.run, pure] at ok
  repeat' split at ok
  all_goals simp_all [dpRejectRequested]

/-- The fixed Web profile disables the base Host rows. The independent
    preset default and allowlist are both absent from all six enabled rows
    in its bundled preset documents. -/
def stock (group tool : String) (input : Input) (c : Checks) : Option Selection :=
  if dpStock group tool = "" then none else admitted {} input c

theorem stock_only_inherits (group tool : String) (input : Input) (c : Checks) (out : Selection)
    (ok : stock group tool input c = some out) :
    input = .omitted ∧ out = .inherit ∧ c.liveParent = some c.parent ∧ c.atPrepare = some c.selectedProvider := by
  unfold stock at ok
  split at ok <;> try contradiction
  obtain ⟨parent,provider,pick,_⟩ := admitted_evidence _ _ _ _ ok
  cases input <;> simp_all [select,admitted,dpRejectProvider]

structure Attempt where
  record : Option Nat
  current : Option Nat
  generation : Option Nat
  broken : Bool
  deriving DecidableEq, Repr

/-- All attempts concern the single preset name chosen at entry to retain.
    An exhausted trace denotes no observed successful lease. -/
def retain : List Attempt → Option (Nat × Nat)
  | [] => none
  | a::tail => do
    let key ← a.record
    if a.current != some key then retain tail
    else if dpBroken a.broken a.generation.isNone then none
    else return (key,← a.generation)

theorem retain_exact (attempts : List Attempt) (record generation : Nat) :
    retain attempts = some (record,generation) ↔ ∃ pre a tail,
      attempts = pre++a::tail ∧
      (∀ x ∈ pre, x.record.isSome = true ∧ x.current ≠ x.record) ∧
      a.record = some record ∧ a.current = some record ∧ a.broken = false ∧ a.generation = some generation := by
  induction attempts with
  | nil => simp [retain]
  | cons a rest ih =>
    constructor
    · intro h
      cases r : a.record with
      | none => simp [retain,r] at h
      | some k =>
        by_cases same : a.current = some k
        · cases g : a.generation <;> cases b : a.broken <;> simp_all [retain,dpBroken]
          exact ⟨[],by simp_all⟩
        · simp [retain,r,same] at h
          obtain ⟨pre,b,tail,eq,skip,brec,bcur,healthy,gen⟩ := ih.mp h
          exact ⟨a::pre,b,tail,by simp [eq],by simpa [r,same] using skip,brec,bcur,healthy,gen⟩
    · rintro ⟨pre,b,tail,eq,skip,br,bc,h,g⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        simp [retain,br,bc,h,g,dpBroken]
      | cons x xs =>
        simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        obtain ⟨present,changed⟩ := skip a (by simp)
        have tailOK := ih.mpr ⟨xs,b,tail,rfl,fun y hy=>skip y (List.mem_cons_of_mem a hy),br,bc,h,g⟩
        cases r : a.record <;> simp_all [retain]

/-- For one concrete generation, identities below represent distinct binding
    owners or outstanding leases. Rebinding away, disposal, and finally in
    mount each release their own prior acquisition. -/
structure Life where
  holders : List Nat := []
  users : Nat := 0
  retired : Bool := false
  listed : Bool := true
  deriving DecidableEq, Repr

inductive Op | acquire (who : Nat) | release (who : Nat) | retire | unrelated deriving DecidableEq, Repr

def collect (s : Life) := if dpKeep s.retired s.users then s else {s with listed := false}

def advance (s : Life) : Op → Life
  | .acquire id => if s.listed && !s.holders.contains id then {s with holders := id::s.holders, users := s.users+1} else s
  | .release id => if s.holders.contains id then collect {s with holders := s.holders.erase id, users := s.users-1} else s
  | .retire => collect {s with retired := true}
  | .unrelated => s

def Sound (s : Life) := s.users = s.holders.length ∧ (s.holders ≠ [] → s.listed = true)

private theorem collect_sound (s : Life) (ok : Sound s) : Sound (collect s) := by
  unfold collect
  split
  · exact ok
  · simp_all [Sound,dpKeep]

theorem advance_sound (s : Life) (op : Op) (ok : Sound s) : Sound (advance s op) := by
  cases op with
  | unrelated => exact ok
  | retire => exact collect_sound _ ok
  | acquire id =>
    simp only [advance]
    split
    · simp_all [Sound]
    · exact ok
  | release id =>
    simp only [advance]
    split
    next h =>
      apply collect_sound
      have mem : id ∈ s.holders := by simpa using h
      obtain ⟨count,listed⟩ := ok
      have old : s.holders ≠ [] := by intro eq; simp [eq] at mem
      simp [Sound,count,List.length_erase_of_mem mem,listed old]
    · exact ok

theorem retained_history (ops : List Op) (s : Life) (ok : Sound s) :
    Sound (ops.foldl advance s) := by
  induction ops generalizing s with
  | nil => exact ok
  | cons x xs ih => exact ih _ (advance_sound _ _ ok)

theorem held_generation_listed (ops : List Op) (child : Nat) (s : Life) (ok : Sound s)
    (held : child ∈ (ops.foldl advance s).holders) : (ops.foldl advance s).listed = true := by
  apply (retained_history _ _ ok).2
  intro empty; simp [empty] at held

/-- At a successful composeFrom, the scope edge of the parent selects the
    parent's actual retained generation, irrespective of the current roster. -/
def joinParent (parentGeneration : Option Nat) (retained : Nat → Bool) (already hasScope : Bool) : Option Nat := do
  let revision ← parentGeneration
  if retained revision && !already && hasScope then some revision else none

theorem joined_exact (link : Option Nat) (get : Nat → Bool) (already hasScope : Bool) (g : Nat) :
    joinParent link get already hasScope = some g ↔ link = some g ∧ get g = true ∧ already = false ∧ hasScope = true := by
  cases link <;> simp [joinParent,ite_eq_iff]
  grind

/-- Direct executable lookup in the joined scope. All inputs represent the
    state at lookup time, including possible tool-level replacement. -/
def stockBody (group tool : String) (input : Input) (c : Checks) (parentGen : Option Nat)
    (present : Nat → Bool) (already hasScope : Bool) (key : String) (global : Option (ToolScope.Registration α))
    (layers : Nat → List (ToolScope.Layer α)) (own : ToolScope.Layer α) : Option α := do
  let .inherit ← stock group tool input c | none
  let generation ← joinParent parentGen present already hasScope
  ToolScope.executable (ToolScope.visible key global (layers generation) own)

theorem default_body_origin (group tool : String) (input : Input) (c : Checks) (parentGen : Option Nat)
    (present : Nat → Bool) (already hasScope : Bool) (key : String) (global : Option (ToolScope.Registration α))
    (layers : Nat → List (ToolScope.Layer α)) (own : ToolScope.Layer α) (body : α)
    (run : stockBody group tool input c parentGen present already hasScope key global layers own = some body) :
    input = .omitted ∧ c.liveParent = some c.parent ∧ c.atPrepare = some c.selectedProvider ∧
    ∃ g, parentGen = some g ∧ present g = true ∧ ∃ reg : ToolScope.Registration α,
      reg.definition = body ∧ reg.conditional = false ∧
      (own.entry = some reg ∨ (own.entry = none ∧ ToolScope.nearest global (layers g) = some reg ∧
        ToolScope.passes key (layers g) = true ∧ own.filters.all (ToolScope.permits · key) = true)) := by
  cases sel : stock group tool input c <;> simp [stockBody,sel] at run
  case some choice =>
    obtain ⟨omitted,rfl,live,provider⟩ := stock_only_inherits _ _ _ _ _ sel
    cases edge : joinParent parentGen present already hasScope with
    | none => simp [edge] at run
    | some g =>
      obtain ⟨ident,available,_,_⟩ := (joined_exact ..).mp edge
      cases seen : ToolScope.visible key global (layers g) own with
      | none => simp [edge,seen,ToolScope.executable] at run
      | some reg =>
        cases cond : reg.conditional <;> simp [edge,seen,ToolScope.executable,cond] at run
        exact ⟨omitted,live,provider,g,ident,available,reg,run,cond,(ToolScope.shared_generation_source ..).mp seen⟩

end HarnessSecurity.DelegationPreset
