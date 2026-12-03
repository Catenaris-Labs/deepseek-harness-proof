import BatchAdmission
import JournalSeq
import «SlotReferencesProgram.types»

namespace HarnessSecurity.SlotReferences
open Pure
abbrev Block := BatchAdmission.Block
/-- The group activation and its array index identify an occurrence independently of its public ID. -/
abbrev Key := Nat × Nat

inductive Row (α : Type)
  | other
  | call (owner : Key) (block : Block)
  | result (owner : Key) (block : Block) (value : α) (sources : List (Option Nat))

structure Cell (α : Type) where
  block : Block
  source : Option Nat
  ready : Option α

structure State (α : Type) where
  log : List (Row α)
  cells : Key → Option (Cell α)
  committed : Nat → Nat

def initial (before : Nat) : State α := ⟨List.replicate before .other,fun _ => none,fun _ => 0⟩

def put (store : Key → Option (Cell α)) (k : Key) (c : Cell α) :=
  fun j => if j = k then some c else store j

def start (logging : Bool) (s : State α) (k : Key) (b : Block) : State α × Option Nat :=
  if srSkipStartLog logging then (s,none)
  else ({s with log := s.log ++ [Row.call k b]},some (journalSingleSeq s.log.length).toNat)

def sources : Option Nat → List (Option Nat)
  | some n => (dshResultSources n).toList.map (fun i => some i.toNat)
  | none => [none]

def publish (logging : Bool) (s : State α) (k : Key) (b : Block) (v : α) (ref : Option Nat) :=
  if srLogResult logging then {s with log := s.log ++ [.result k b v (sources ref)]} else s

inductive Action (α : Type)
  | foreign
  | beginSlot (key : Key)
  | settle (key : Key) (raw : α)
  /-- One iteration of commitReady. finish receives the actual slot value;
      none covers interruption before successful result append. -/
  | commit (group : Nat) (finish : α → Option α)
  | skip (key : Key) (synthetic : α) (appendOK : Bool)

def step (plan : Nat → List Block) (logging : Bool) (s : State α) : Action α → State α
  | .foreign => {s with log := s.log ++ [.other]}
  | .beginSlot k => match (plan k.1)[k.2]? with
    | none => s
    | some b =>
      let (s',ref) := start logging s k b
      {s' with cells := put s'.cells k ⟨b,ref,none⟩}
  | .settle k v => match s.cells k with
    | none => s
    | some c => {s with cells := put s.cells k {c with ready := some v}}
  | .commit group finish =>
      let i := s.committed group
      let k := (group,i)
      if !srReadsSlot i (plan group).length then s else
      match (plan group)[i]?,s.cells k with
      | some b,some c =>
        if srWait c.ready.isSome then s else match c.ready.bind finish with
        | none => s
        | some v => {publish logging s k b v c.source with committed := fun g => if g = group then i+1 else s.committed g}
      | _,_ => s
  | .skip k v ok => match (plan k.1)[k.2]? with
    | none => s
    | some b =>
      let (s',ref) := start logging s k b
      if ok then publish logging s' k b v ref else s'

def run (plan : Nat → List Block) (logging : Bool) (s : State α) (actions : List (Action α)) :=
  actions.foldl (step plan logging) s

/-- The ghost owner labels are erased on the wire. seq is the actual source field. -/
def Linked (log : List (Row α)) : Prop :=
  ∀ (j : Nat) (k : Key) (b : Block) (v : α) (refs : List (Option Nat)), log[j]? = some (.result k b v refs) →
    ∃ i < j, refs = [some i] ∧ log[i]? = some (.call k b)

def Receipts (plan : Nat → List Block) (s : State α) : Prop :=
  ∀ k c, s.cells k = some c → ∃ i, c.source = some i ∧ (plan k.1)[k.2]? = some c.block ∧
    s.log[i]? = some (.call k c.block)

private theorem keep {xs : List β} {i : Nat} {x : β} (h : xs[i]? = some x) (ys : List β) :
    (xs++ys)[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
  exact h

private theorem extend {log : List (Row α)} (sound : Linked log) (r : Row α)
    (fresh : ∀ k b v refs, r = .result k b v refs → ∃ i < log.length, refs = [some i] ∧ log[i]? = some (.call k b)) :
    Linked (log ++ [r]) := by
  intro j k b v refs member
  by_cases old : j < log.length
  · rw [List.getElem?_append_left old] at member
    obtain ⟨i,before,eq,src⟩ := sound _ _ _ _ _ member
    exact ⟨i,before,eq,keep src _⟩
  · rw [List.getElem?_append_right (by omega)] at member
    cases diff : j-log.length with
    | succ n => simp [diff] at member
    | zero =>
      have same : j = log.length := by omega
      have eq : r = .result k b v refs := by simpa [diff] using member
      obtain ⟨i,before,source,origin⟩ := fresh _ _ _ _ eq
      exact ⟨i,same ▸ before,source,keep origin _⟩

private theorem single_source (i : Nat) : sources (some i) = [some i] := rfl

private theorem publish_ok (plan : Nat → List Block) (s : State α) (k : Key) (b : Block) (v : α) (i : Nat)
    (receipt : s.log[i]? = some (.call k b)) (ok : Linked s.log ∧ Receipts plan s) :
    Linked (publish true s k b v (some i)).log ∧ Receipts plan (publish true s k b v (some i)) := by
  constructor
  · apply extend ok.1
    intro key block value refs eq
    cases eq
    exact ⟨i,(List.getElem?_eq_some_iff.mp receipt).choose,single_source _,receipt⟩
  · intro key c live
    obtain ⟨n,ref,hb,hs⟩ := ok.2 key c live
    exact ⟨n,ref,hb,keep hs _⟩

private theorem append_safe (s : State α) (plan : Nat → List Block) (r : Row α)
    (notResult : ∀ k b v refs, r ≠ .result k b v refs) (ok : Linked s.log ∧ Receipts plan s) :
    Linked (s.log ++ [r]) ∧ Receipts plan {s with log := s.log ++ [r]} := by
  refine ⟨extend ok.1 r (fun k b v refs h => False.elim (notResult k b v refs h)),?_⟩
  intro k c h
  obtain ⟨n,ref,b,src⟩ := ok.2 _ _ h
  exact ⟨n,ref,b,keep src _⟩

private theorem preserved (plan : Nat → List Block) (s : State α) (a : Action α)
    (ok : Linked s.log ∧ Receipts plan s) : Linked (step plan true s a).log ∧ Receipts plan (step plan true s a) := by
  cases a with
  | foreign => exact append_safe _ _ _ (by intros; simp) ok
  | beginSlot k =>
    cases hb : (plan k.1)[k.2]? with
    | none => simpa [step,hb] using ok
    | some b =>
      have old := append_safe _ _ (.call k b) (by intros; simp) ok
      simp only [step,hb,start,srSkipStartLog]
      refine ⟨old.1,?_⟩
      intro j c live
      by_cases same : j = k
      · subst j; simp [put] at live; subst c
        exact ⟨s.log.length,rfl,hb,by simp⟩
      · exact old.2 j c (by simpa [put,same] using live)
  | settle k v =>
    cases h : s.cells k with
    | none => simpa [step,h] using ok
    | some c =>
      simp only [step,h]
      refine ⟨ok.1,?_⟩
      intro j d live
      by_cases same : j = k
      · subst j; simp [put] at live; subst d; exact ok.2 k c h
      · exact ok.2 _ _ (by simpa [put,same] using live)
  | commit g f =>
    simp only [step]
    split <;> try exact ok
    split <;> try exact ok
    rename_i b c hb hc
    split <;> try exact ok
    split <;> try exact ok
    rename_i v hv
    obtain ⟨i,ref,hplan,src⟩ := ok.2 _ _ hc
    have eq : b = c.block := Option.some.inj (hb.symm.trans hplan)
    subst b
    rw [ref]
    exact publish_ok _ _ _ _ _ _ src ok
  | skip k v success =>
    cases hb : (plan k.1)[k.2]? with
    | none => simpa [step,hb] using ok
    | some b =>
      let s' := {s with log := s.log ++ [Row.call k b]}
      have old : Linked s'.log ∧ Receipts plan s' := append_safe _ _ _ (by intros; simp) ok
      cases success with
      | false => simpa [step,hb,start,srSkipStartLog,s'] using old
      | true => exact (by simpa [step,hb,start,srSkipStartLog,journalSingleSeq,s'] using
                            publish_ok plan s' k b v s.log.length (by simp [s']) old)

theorem journal_origin (plan : Nat → List Block) (before : Nat) (actions : List (Action α)) :
    Linked (run plan true (initial before) actions).log ∧ Receipts plan (run plan true (initial before) actions) := by
  have base : Linked (initial (α:=α) before).log ∧ Receipts plan (initial (α:=α) before) := by
    constructor
    · intro j k b v refs member
      have h := List.mem_of_getElem? member
      simp [initial] at h
    · simp [Receipts,initial]
  have all (s : State α) (xs : List (Action α)) (h : Linked s.log ∧ Receipts plan s) :
      Linked (run plan true s xs).log ∧ Receipts plan (run plan true s xs) := by
    induction xs generalizing s with
    | nil => exact h
    | cons t tail ih => exact ih _ (preserved _ _ _ h)
  exact all _ actions base

theorem distinct_origins (plan : Nat → List Block) (before : Nat) (actions : List (Action α))
    (first second : Nat) (a b : Key) (ba bb : Block) (va vb : α) (refs : List (Option Nat))
    (ha : (run plan true (initial before) actions).log[first]? = some (.result a ba va refs))
    (hb : (run plan true (initial before) actions).log[second]? = some (.result b bb vb refs)) : a = b := by
  have linked := (journal_origin plan before actions).1
  obtain ⟨i,_,hi,ai⟩ := linked _ _ _ _ _ ha
  obtain ⟨j,_,hj,bj⟩ := linked _ _ _ _ _ hb
  have eq : i = j := by simpa using hi.symm.trans hj
  subst j
  exact (Row.call.inj (Option.some.inj (ai.symm.trans bj))).1

theorem ready_commit (plan : Nat → List Block) (s : State α) (g : Nat) (b : Block)
    (c : Cell α) (raw final : α) (finish : α → Option α)
    (hb : (plan g)[s.committed g]? = some b) (hc : s.cells (g,s.committed g) = some c)
    (ready : c.ready = some raw) (success : finish raw = some final) :
    let next := step plan true s (.commit g finish)
    next.log = s.log ++ [.result (g,s.committed g) b final (sources c.source)] ∧
    next.committed g = s.committed g + 1 := by
  have bound := (List.getElem?_eq_some_iff.mp hb).choose
  simp [step,srReadsSlot,bound,hc,ready,srWait,success,publish,srLogResult]
  simpa [bound] using hb

theorem unready_waits (plan : Nat → List Block) (logging : Bool) (s : State α) (g : Nat)
    (finish : α → Option α) (gap : (s.cells (g,s.committed g)).bind Cell.ready = none) :
    step plan logging s (.commit g finish) = s := by
  cases hc : s.cells (g,s.committed g) with
  | none => simp [step,hc]
  | some c =>
    have h : c.ready = none := by simpa [hc] using gap
    simp [step,hc,srWait]
    split <;> simp_all

theorem skip_writes_pair (plan : Nat → List Block) (s : State α) (k : Key) (b : Block) (v : α)
    (hb : (plan k.1)[k.2]? = some b) :
    (step plan true s (.skip k v true)).log =
      (s.log ++ [.call k b]) ++ [.result k b v [some s.log.length]] := by
  simp [step,hb,start,srSkipStartLog,publish,srLogResult,journalSingleSeq,single_source]

end HarnessSecurity.SlotReferences
