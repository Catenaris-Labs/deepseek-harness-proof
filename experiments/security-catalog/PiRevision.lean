import PiRevisionSource
import PiShared

namespace HarnessSecurity.PiRevision

open FileReport (Metadata)
open PiShared (Cache Content Control)

theorem agrees_with_dsh (m : Metadata) : Source.token m = FileReport.token m := rfl

private theorem no_colon_nat (n : Nat) : ':' ∉ n.repr.toList := by
  rw [Nat.repr_eq_ofList_toDigits]
  intro h
  simp only [String.toList_ofList] at h
  have bad := Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) h
  contradiction

private theorem no_colon (n : Int) : ':' ∉ (toString n).toList := by
  cases n with
  | ofNat n => exact no_colon_nat n
  | negSucc n =>
    change ':' ∉ ("-" ++ n.succ.repr).toList
    simpa using no_colon_nat n.succ

private def parts (m : Metadata) := [m.dev,m.ino,m.size,m.mtimeNs,m.ctimeNs].map (fun i => (toString i).toList)

private theorem tokenize (m : Metadata) : (Source.token m).toList.splitOn ':' = parts m := by
  have chars : (Source.token m).toList = [':'].intercalate (parts m) := by
    simp [Source.token,parts,List.intercalate,List.intersperse,List.append_assoc]
  rw [chars]
  apply List.splitOn_intercalate
  · intro part h
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp h
    exact no_colon n
  · simp [parts]

theorem token_injective : Function.Injective Source.token := by
  intro a b eq
  have ordered := congrArg (fun s : String => s.toList.splitOn ':') eq
  simp only [tokenize] at ordered
  have same (x y : Int) (h : (toString x).toList = (toString y).toList) : x = y :=
    Int.repr_injective (String.toList_inj.mp h)
  cases a; cases b
  simp [parts] at ordered
  obtain ⟨a,b,c,d,e⟩ := ordered
  congr <;> apply same <;> assumption

def revision (s : Option Metadata) := s.map Source.token

theorem cache_hit_iff (recorded observed : Option Metadata) :
    Source.revisionMatches (revision observed).isSome (revision observed == revision recorded) = true ↔
      ∃ m, observed = some m ∧ recorded = some m := by
  change ((revision observed).isSome && (revision observed == revision recorded)) = true ↔ _
  cases observed <;> cases recorded <;> simp [revision,token_injective.eq_iff]
  all_goals grind

theorem admitted_from_stat (c : Control) (recorded observed : Option Metadata) (signal : Bool) :
    (PiShared.admit c (revision recorded) ⟨true,revision observed,signal,none⟩).2 = .cached ↔
      ∃ m, observed = some m ∧ recorded = some m := by
  rw [← cache_hit_iff]
  cases signal <;> simp only [PiShared.admit,PiShared.Predicates.direct,Projection.Expr.eval]
  all_goals cases h : PiShared.Predicates.hit (revision observed).isSome (revision observed == revision recorded) <;>
    simp_all [PiShared.Predicates.hit,Source.revisionMatches,Projection.Expr.eval]
  all_goals grind

/-- A distinct JS object for each fresh cell; only the first nonempty path
    can hold the module's shared readState pointer. -/
inductive Cell where
  | common | localCell (serial : Nat)
  deriving BEq, DecidableEq, Repr

structure Registry where
  owner : Option String := none
  serial : Nat := 0
  deriving BEq, Repr

def allocate (s : Registry) (p : String) : Registry × Cell :=
  let named := !p.isEmpty
  let claim := Source.claimFirst named s.owner.isSome
  let reuse := Source.preferShared named (s.owner == some p)
  (⟨if claim then some p else s.owner,s.serial + 1⟩,
   if claim || reuse then .common else .localCell s.serial)

def assign (s : Registry) : List String → List Cell
  | [] => []
  | p::ps =>
    let (next,id) := allocate s p
    id :: assign next ps

def cellsForOwner (owner : Option String) (n : Nat) : List String → List Cell
  | [] => []
  | p :: ps => (if !p.isEmpty && owner == some p then .common else .localCell n) ::
    cellsForOwner owner (n+1) ps

private theorem assigned_owner (owner : String) (n : Nat) (ps : List String) :
    assign ⟨some owner,n⟩ ps = cellsForOwner (some owner) n ps := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    simp [assign,allocate,Source.claimFirst,Source.preferShared,Projection.Expr.eval,cellsForOwner,ih]

/-- Across the entire constructor history, exactly those instances at the
    first nonempty path share a cell. Every other position gets its own id. -/
theorem assigned_from_empty (ps : List String) (n : Nat) :
    assign ⟨none,n⟩ ps = cellsForOwner (ps.find? fun p => !p.isEmpty) n ps := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    cases empty : p.isEmpty <;>
      simp [assign,allocate,Source.claimFirst,Source.preferShared,Projection.Expr.eval,cellsForOwner,
        List.find?,empty,assigned_owner,ih]

/-- The synchronous withLock must return before parsing or publication.
    Failure, including an unlock exception, preserves the selected cache. -/
inductive Read (α : Type) where
  | failed | returned (stat : Option Metadata) (content : Content α)

structure Saved (α : Type) where
  data : α
  stat : Option Metadata

def publication (empty : α) (p : String) : Read α → Option (Saved α)
  | .failed => none
  | .returned stat value => match value with
    | .invalid _ => none
    | .empty => some ⟨empty,if p.isEmpty then none else stat⟩
    | .parsed data => some ⟨data,if p.isEmpty then none else stat⟩

def syncReload (old : Saved α) (empty : α) (p : String) (r : Read α) :=
  (publication empty p r).getD old

def Saved.asCache (s : Saved α) : Cache α := ⟨s.data,revision s.stat⟩

theorem callback_agrees (old : Saved α) (empty : α) (p : String) (stat : Option Metadata) (v : Content α) :
    (syncReload old empty p (.returned stat v)).asCache =
      (PiShared.locked old.asCache empty (!p.isEmpty) (revision stat) v).1 := by
  cases h : p.isEmpty <;> cases v <;> simp [syncReload,publication,Saved.asCache,PiShared.locked,
    PiShared.publish,h,revision]

def replay (old : Saved α) (empty : α) (p : String) (reads : List (Read α)) :=
  reads.foldl (fun previous r => syncReload previous empty p r) old

private theorem replay_latest (old : Saved α) (empty : α) (p : String) (rs : List (Read α)) :
    replay old empty p rs = (rs.reverse.findSome? (publication empty p)).getD old := by
  induction rs generalizing old with
  | nil => rfl
  | cons r rs ih =>
    change replay (syncReload old empty p r) empty p rs = _
    rw [ih,List.reverse_cons,List.findSome?_append,List.findSome?_singleton]
    cases rs.reverse.findSome? (publication empty p) <;> rfl

/-- Starting with no sampled revision, a cache hit has a specific last published
    value. No later read in the history published anything. -/
theorem hit_has_source (empty : α) (p : String) (reads : List (Read α)) (stat : Option Metadata)
    (c : Control) (signal : Bool) (cached : Saved α)
    (state : replay ⟨empty,none⟩ empty p reads = cached)
    (hit : (PiShared.admit c (revision cached.stat) ⟨true,revision stat,signal,none⟩).2 = .cached) :
    ∃ earlier event later m, reads = earlier ++ event :: later ∧ publication empty p event = some cached ∧
      (∀ x ∈ later, publication empty p x = none) ∧ stat = some m ∧ cached.stat = some m := by
  obtain ⟨m,observed,stored⟩ := (admitted_from_stat ..).mp hit
  rw [replay_latest] at state
  cases last : reads.reverse.findSome? (publication empty p) with
  | none => rw [last] at state; cases state; contradiction
  | some latest =>
    rw [last] at state
    change latest = cached at state
    subst latest
    obtain ⟨a,e,b,h,he,ha⟩ := List.findSome?_eq_some_iff.mp last
    refine ⟨b.reverse,e,a.reverse,m,?_,he,?_,observed,stored⟩
    · simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse h
    · intro x hx; exact ha x (List.mem_reverse.mp hx)

structure Construction (α : Type) where
  registry : Registry
  id : Cell
  cache : Saved α
  didReload : Bool

def construct (s : Registry) (existing : Cell → Saved α) (empty : α) (p : String)
    (seen : Option Metadata) (read : Read α) : Construction α :=
  let (next,id) := allocate s p
  let reused := Source.preferShared (!p.isEmpty) (s.owner == some p)
  let initial := if reused then existing id else ⟨empty,none⟩
  let skip := !p.isEmpty && Source.revisionMatches (revision seen).isSome (revision seen == revision initial.stat)
  ⟨next,id,if skip then initial else syncReload initial empty p read,!skip⟩

theorem constructor_hit_iff (s : Registry) (old : Cell → Saved α) (empty : α) (p : String)
    (seen : Option Metadata) (read : Read α) :
    (construct s old empty p seen read).didReload = false ↔
      p.isEmpty = false ∧ s.owner = some p ∧ ∃ m, seen = some m ∧ (old .common).stat = some m := by
  cases named : p.isEmpty <;> by_cases same : s.owner = some p <;>
    simp [construct,allocate,Source.preferShared,Source.claimFirst,Projection.Expr.eval,named,same,cache_hit_iff]

theorem different_path_private (owner p : String) (different : p ≠ owner) (serial : Nat)
    (left right : Cell → Saved α) (empty : α) (seen : Option Metadata) (read : Read α) :
    construct ⟨some owner,serial⟩ left empty p seen read =
      construct ⟨some owner,serial⟩ right empty p seen read := by
  simp [construct,Source.preferShared,Projection.Expr.eval,Ne.symm different]

structure OpenRequest (α : Type) where
  path : String
  seen : Option Metadata
  read : Read α

def openOne (s : Registry) (memory : Cell → Saved α) (empty : α) (r : OpenRequest α) :=
  construct s memory empty r.path r.seen r.read

def install (memory : Cell → Saved α) (c : Construction α) (id : Cell) :=
  if id = c.id then c.cache else memory id

def commonHistory (s : Registry) (memory : Cell → Saved α) (empty : α) :
    List (OpenRequest α) → List (Saved α)
  | [] => []
  | r :: rest =>
    let c := openOne s memory empty r
    let next := install memory c
    next .common :: commonHistory c.registry next empty rest

/-- Requests on other paths may change freely. Requests that touch the
    protected path must agree on the samples and synchronous read outcome. -/
def agreeAt (owner : String) (a b : OpenRequest α) : Prop :=
  a.path = owner ∨ b.path = owner → a = b

private theorem still_owned (owner : String) (serial : Nat) (mem : Cell → Saved α) (empty : α) (r : OpenRequest α) :
    (openOne ⟨some owner,serial⟩ mem empty r).registry = ⟨some owner,serial+1⟩ := by
  simp [openOne,construct,allocate,Source.claimFirst,Projection.Expr.eval]

private theorem owner_step (owner : String) (named : owner.isEmpty = false) (serial : Nat)
    (left right : Cell → Saved α) (empty : α) (a b : OpenRequest α) (same : left .common = right .common)
    (agree : agreeAt owner a b) :
    install left (openOne ⟨some owner,serial⟩ left empty a) .common =
      install right (openOne ⟨some owner,serial⟩ right empty b) .common := by
  by_cases onPath : a.path = owner
  · obtain rfl := agree (Or.inl onPath)
    simp [install,openOne,construct,allocate,Source.preferShared,Source.claimFirst,Projection.Expr.eval,onPath,named,same]
  · have other : b.path ≠ owner := by
      intro h
      exact onPath (agree (Or.inr h) ▸ h)
    simp [install,openOne,construct,allocate,Source.preferShared,Source.claimFirst,Projection.Expr.eval,
      Ne.symm onPath,Ne.symm other,same]

theorem other_paths_isolated (owner : String) (named : owner.isEmpty = false) (serial : Nat)
    (left right : Cell → Saved α) (empty : α) (history : List (OpenRequest α × OpenRequest α))
    (same : left .common = right .common) (agree : ∀ x ∈ history, agreeAt owner x.1 x.2) :
    commonHistory ⟨some owner,serial⟩ left empty (history.map Prod.fst) =
      commonHistory ⟨some owner,serial⟩ right empty (history.map Prod.snd) := by
  induction history generalizing serial left right with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have eq := owner_step owner named serial left right empty a b same (agree _ (List.mem_cons_self ..))
    simp only [List.map_cons,commonHistory,still_owned]
    exact congrArg₂ List.cons eq (ih _ _ _ eq (fun x hx => agree x (by simp [hx])))

/-- On a cache hit the outer Pi list obtains the published rows even when
    the backend input passed to the current call would return an error. -/
theorem cache_hit_lists_rows (c : Control) (cached : Saved CredentialListIR.Rows) (seen : Option Metadata)
    (signal : Bool) (observed : ∃ m, seen = some m ∧ cached.stat = some m)
    (fallback : CredentialListIR.Rows) (results : Nat → PiShared.Winner CredentialListIR.Rows) :
    (PiShared.listed id (PiShared.admit c (revision cached.stat) ⟨true,revision seen,signal,none⟩).2
      signal cached.data fallback results none).outcome = .fulfilled (CredentialList.piRows cached.data) := by
  rw [(admitted_from_stat c cached.stat seen signal).mpr observed]
  cases signal with
  | false => exact (CredentialList.pi_results ⟨fun _ => .ok cached.data,Except.ok,false⟩ _ cached.data rfl rfl).2
  | true => exact (CredentialList.pi_results ⟨fun _ => .ok cached.data,Except.ok,true⟩ _ cached.data rfl rfl).2

end HarnessSecurity.PiRevision
