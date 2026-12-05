import PiJSONWire
import PiSessionAudit
import PiNestedData
import «PiNestedProgram.types»

namespace HarnessSecurity.PiNestedAudit
open PiNestedData

structure Input where
  id : String
  name : String
  /-- JSON.stringify after nullish defaulting, before the independent parse copy. -/
  wire : String
  deriving BEq, DecidableEq, Repr

def fromArgs (id name : String) (args : PiBody.Value) : Input :=
  ⟨id,name,match args with | .undef | .null => "{}" | v => PiJSONWire.text v⟩

def Input.bytes (x : Input) := x.wire.toUTF8.size

inductive Arguments
  | saved (wire : String)
  | omitted (bytes : Nat)
  deriving BEq, DecidableEq, Repr

structure Label where
  id : String
  name : String
  status : String
  deriving BEq, DecidableEq, Repr

structure Row where
  label : Label
  args : Arguments
  /-- The source slice operates on UTF-16 units, including unpaired surrogates. -/
  errorUnits : Option (List Nat) := none
  duration : Option Nat := none
  deriving BEq, DecidableEq, Repr

structure Recorder where
  rows : List Row := []
  used : Nat := 0
  lossless : Bool := true
  deriving BEq, DecidableEq, Repr

def label (x : Input) : Label := ⟨x.id,x.name,initialStatus⟩

def record (s : Recorder) (x : Input) : Recorder :=
  if Pure.nestedDrop s.rows.length then {s with lossless := false}
  else if Pure.nestedOmit x.bytes s.used then
    {s with rows := s.rows ++ [⟨label x,.omitted x.bytes,none,none⟩], lossless := false}
  else {s with rows := s.rows ++ [⟨label x,.saved x.wire,none,none⟩], used := s.used + x.bytes}

structure End where
  failed : Bool
  errorText : List Nat
  /-- Rounded elapsed milliseconds observed at finish. -/
  elapsed : Nat
  deriving BEq, Repr

def completed (l : Label) (e : End) := {l with status := Pure.nestedStatus e.failed}

def finishRow (e : End) (r : Row) : Row :=
  {r with
    label := completed r.label e
    duration := some e.elapsed
    errorUnits := if e.failed && !e.errorText.isEmpty then some (e.errorText.take maxErrorChars) else r.errorUnits}

inductive Event
  | start (x : Input)
  /-- Index of the object returned by start in this recorder; a dropped
  occurrence gets an out-of-range index and never acquires a row. -/
  | finish (occurrence : Nat) (outcome : End)
  deriving Repr

def step (s : Recorder) : Event → Recorder
  | .start x => record s x
  | .finish i e => {s with rows := s.rows.modify i (finishRow e)}

def history : List Event → Recorder
  | [] => {}
  | e :: past => step (history past) e

/-- Unbounded history. All starts survive and a finish changes only the
corresponding occurrence, regardless of the spelling of its visible id. -/
def labels : List Event → List Label
  | [] => []
  | .start x :: past => labels past ++ [label x]
  | .finish i e :: past => (labels past).modify i (fun l => completed l e)

def starts : List Event → List Input
  | [] => []
  | .start x :: past => starts past ++ [x]
  | .finish _ _ :: past => starts past

def total (xs : List Input) := (xs.map Input.bytes).sum
def Fits (xs : List Input) := xs.length ≤ maxCalls ∧ total xs ≤ maxArgumentBytesTotal ∧
  ∀ x ∈ xs, x.bytes ≤ maxArgumentBytesPerCall

private theorem map_change (f : α → β) (g : α → α) (h : β → β)
    (commute : ∀ x, f (g x) = h (f x)) (xs : List α) (i : Nat) :
    (xs.modify i g).map f = (xs.map f).modify i h := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons a as ih =>
    cases i with
    | zero => simp [List.modify,commute]
    | succ n => exact congrArg (List.cons (f a)) (ih n)

private theorem data_unchanged (s : Recorder) (i : Nat) (e : End) :
    ((s.rows.modify i (finishRow e)).map Row.args) = s.rows.map Row.args := by
  rw [map_change Row.args (finishRow e) id (fun _ => rfl)]
  simp

theorem label_prefix (es : List Event) :
    (history es).rows.map Row.label = (labels es).take maxCalls := by
  induction es with
  | nil => rfl
  | cons e past ih =>
    cases e with
    | finish i e =>
      simp only [history,step,labels,List.take_modify]
      rw [map_change Row.label _ (fun l => completed l e) (fun _ => rfl),ih]
    | start x =>
      have size := congrArg List.length ih
      simp only [List.length_map,List.length_take] at size
      by_cases full : maxCalls ≤ (labels past).length
      · have drop : Pure.nestedDrop (history past).rows.length = true := by
          simp only [Pure.nestedDrop,decide_eq_true_eq]
          simp [maxCalls] at size full
          omega
        simpa [history,step,record,drop,labels,List.take_append_of_le_length full] using ih
      · have less : (labels past).length < maxCalls := by omega
        have stored : (history past).rows.length = (labels past).length := by omega
        have keep : Pure.nestedDrop (history past).rows.length = false := by
          simp [Pure.nestedDrop,stored,maxCalls] at less ⊢
          omega
        have fits : (labels past ++ [label x]).length ≤ maxCalls := by simp; omega
        simp only [history,step,record,keep,labels,List.take_of_length_le fits,Bool.false_eq_true,ite_false]
        split <;> simp [ih,List.take_of_length_le (Nat.le_of_lt less)]

private theorem counts (es : List Event) : (labels es).length = (starts es).length := by
  induction es with
  | nil => rfl
  | cons e past ih => cases e <;> simp [labels,starts,ih]

private theorem fits_snoc (xs : List Input) (x : Input) :
    Fits (xs ++ [x]) ↔ Fits xs ∧ xs.length < maxCalls ∧
      x.bytes ≤ maxArgumentBytesPerCall ∧ total xs + x.bytes ≤ maxArgumentBytesTotal := by
  simp only [Fits,List.length_append,List.length_cons,List.length_nil,total,List.map_append,List.map_cons,
    List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,List.mem_append,List.mem_singleton]
  constructor
  · rintro ⟨len,bytes,each⟩
    exact ⟨⟨by omega,by omega,fun a mem => each a (.inl mem)⟩,by omega,each x (.inr rfl),bytes⟩
  · rintro ⟨⟨_,_,each⟩,len,one,allBytes⟩
    exact ⟨by omega,allBytes,fun a mem => mem.elim (each a) (fun h => h ▸ one)⟩

/-- lossless is the recorder's sticky internal bit. It measures all attempted
starts, including arguments and rows that did not enter the retained data. -/
theorem budget_history (es : List Event) :
    ((history es).lossless = true ↔ Fits (starts es)) ∧
    ((history es).lossless = true →
      (history es).used = total (starts es) ∧ (history es).rows.map Row.args =
        (starts es).map (fun x => Arguments.saved x.wire)) := by
  induction es with
  | nil => simp [history,starts,Fits,total,maxCalls,maxArgumentBytesTotal]
  | cons e past ih =>
    cases e with
    | finish i e => simpa only [history,step,starts,data_unchanged] using ih
    | start x =>
      have n := congrArg List.length (label_prefix past)
      simp only [List.length_map,List.length_take,counts] at n
      by_cases ok : (history past).lossless = true
      · obtain ⟨used,args⟩ := ih.2 ok
        have prev := ih.1.mp ok
        have bound := prev.1
        have count : (history past).rows.length = (starts past).length := by omega
        have sum : total (starts past ++ [x]) = total (starts past) + x.bytes := by simp [total]
        have d : (Pure.nestedDrop (history past).rows.length = true) ↔ maxCalls ≤ (starts past).length := by
          simp [Pure.nestedDrop,count,maxCalls]
        have o : (Pure.nestedOmit x.bytes (history past).used = true) ↔
            (maxArgumentBytesPerCall < x.bytes ∨ maxArgumentBytesTotal < total (starts past) + x.bytes) := by
          simp [Pure.nestedOmit,used,maxArgumentBytesPerCall,maxArgumentBytesTotal]
          omega
        simp only [history,step,starts,record,fits_snoc,prev,true_and,sum]
        split
        · rename_i h
          have bound := d.mp h
          simp
          omega
        · rename_i h
          have room : (starts past).length < maxCalls := by exact Nat.lt_of_not_ge (fun k => h (d.mpr k))
          split
          · rename_i bad
            have big := o.mp bad
            simp [room]
            omega
          · rename_i good
            have limits := mt o.mpr good
            have one : x.bytes ≤ maxArgumentBytesPerCall := by omega
            have both : total (starts past) + x.bytes ≤ maxArgumentBytesTotal := by omega
            simp [ok,room,one,both,used,args]
      · have prev : ¬Fits (starts past) := fun h => ok (ih.1.mpr h)
        cases d : Pure.nestedDrop (history past).rows.length <;>
          cases o : Pure.nestedOmit x.bytes (history past).used <;>
          simp [history,step,starts,record,d,o,ok,fits_snoc,prev]

structure Summary where
  rows : List Row
  complete : Bool
  deriving BEq, DecidableEq, Repr

def snapshot (s : Recorder) : Option Summary :=
  if s.rows.isEmpty && s.lossless then none
  else some ⟨s.rows,s.lossless && s.rows.all (fun r => Pure.nestedFinished r.label.status)⟩

theorem complete_iff (es : List Event) (v : Summary) (observed : snapshot (history es) = some v) :
    v.complete = true ↔ Fits (starts es) ∧ ∀ l ∈ labels es, l.status ≠ "unfinished" := by
  unfold snapshot at observed
  split at observed
  · contradiction
  · cases observed
    have mapped := label_prefix es
    have budget := (budget_history es).1
    simp only [Bool.and_eq_true,List.all_eq_true,Pure.nestedFinished,decide_eq_true_eq]
    constructor
    · rintro ⟨allKept,doneRows⟩
      have fit := budget.mp allKept
      have len : (labels es).length ≤ maxCalls := (counts es) ▸ fit.1
      rw [List.take_of_length_le len] at mapped
      refine ⟨fit,?_⟩
      intro l mem
      rw [← mapped] at mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      exact doneRows r hr
    · rintro ⟨fit,doneLabels⟩
      refine ⟨budget.mpr fit,?_⟩
      intro r hr
      have mem := List.mem_map_of_mem (f := Row.label) hr
      rw [mapped] at mem
      exact doneLabels _ (List.mem_of_mem_take mem)

/-- Latest successfully returned finish for an already started occurrence. -/
def latest (i : Nat) : List Event → Option End
  | [] => none
  | .start _ :: past => latest i past
  | .finish k e :: past => if i = k ∧ i < (starts past).length then some e else latest i past

theorem status_at (es : List Event) (i : Nat) :
    ((labels es)[i]?).map Label.status =
      ((starts es)[i]?).map (fun _ => ((latest i es).map (fun e => Pure.nestedStatus e.failed)).getD initialStatus) := by
  induction es with
  | nil => rfl
  | cons e past ih =>
    cases e with
    | start x =>
      by_cases inside : i < (starts past).length
      · simpa [labels,starts,latest,List.getElem?_append,counts,inside] using ih
      · have absent : latest i past = none := by
          suffices outside : ∀ (xs : List Event), (starts xs).length ≤ i → latest i xs = none from
            outside past (by omega)
          intro xs
          induction xs with
          | nil => simp [latest]
          | cons e xs tailIH =>
            cases e <;> simp only [starts,latest,List.length_append,List.length_singleton]
            · intro bound; exact tailIH (by omega)
            · intro bound; simp [Nat.not_lt.mpr bound,tailIH bound]
        simp [labels,starts,latest,List.getElem?_append,counts,inside,absent,label]
        cases k : i - (starts past).length <;> rfl
    | finish k e =>
      by_cases same : i = k
      · subst k
        by_cases inside : i < (starts past).length
        · have ok : i < (labels past).length := by simpa [counts] using inside
          simp [labels,starts,latest,inside,List.getElem?_eq_getElem ok,completed]
        · have o : (labels past).length ≤ i := by rw [counts]; omega
          simp [labels,starts,latest,List.getElem?_eq_none o,
            List.getElem?_eq_none (Nat.le_of_not_gt inside)]
      · simpa [labels,starts,latest,List.getElem?_modify,same,Ne.symm same] using ih

theorem complete_means_finished (es : List Event) (v : Summary) (observed : snapshot (history es) = some v) :
    v.complete = true ↔ Fits (starts es) ∧ ∀ i < (starts es).length, (latest i es).isSome = true := by
  rw [complete_iff es v observed]
  apply and_congr_right
  intro _
  constructor
  · intro all i bound
    have live : i < (labels es).length := by simpa [counts] using bound
    have status := status_at es i
    simp only [List.getElem?_eq_getElem live,List.getElem?_eq_getElem bound,Option.map_some] at status
    cases h : latest i es with
    | none =>
      have neq := all _ (List.getElem_mem live)
      simp [h,initialStatus] at status
      contradiction
    | some _ => rfl
  · intro all l mem
    obtain ⟨i,bound,eq⟩ := List.mem_iff_getElem.mp mem
    have live : i < (starts es).length := by simpa [counts] using bound
    have someEnd := all i live
    have status := status_at es i
    simp only [List.getElem?_eq_getElem bound,List.getElem?_eq_getElem live,Option.map_some,Option.some.injEq,eq] at status
    cases h : latest i es with
    | none => simp [h] at someEnd
    | some e => cases f : e.failed <;> simp_all [Pure.nestedStatus]

end HarnessSecurity.PiNestedAudit
