import PiEditSpliceData
import «PiEditSpliceProgram.types»

namespace HarnessSecurity.PiEditSplice

/-- JavaScript slice and indexOf count UTF-16 code units. This model also
    represents non-BMP characters and isolated surrogates at edit boundaries. -/
abbrev Units := List Nat

def scan (afterCR : Bool) : Units → Units
  | [] => []
  | c :: xs => (if afterCR && decide (c = 10) then [] else [if decide (c = 13) then 10 else c]) ++
      scan (decide (c = 13)) xs

def norm := scan false

private def lastCR (prev : Bool) : Units → Bool
  | [] => prev
  | c :: xs => lastCR (decide (c = 13)) xs

private theorem scan_append (prev : Bool) (s t : Units) :
    scan prev (s ++ t) = scan prev s ++ scan (lastCR prev s) t := by
  induction s generalizing prev with
  | nil => rfl
  | cons c s ih => simp only [List.cons_append,scan,lastCR,ih,List.append_assoc]

private theorem start_regular (xs : Units) (h : xs.head? ≠ some 10) : scan true xs = norm xs := by
  cases xs with
  | nil => rfl
  | cons c xs => have hc : c ≠ 10 := by simpa using h
                 simp [scan,norm,hc]

/-- Convert a normalized length into two slices of the original. Each CRLF
    consumes two source units at one normalized position. -/
def cut : Nat → Units → Units × Units
  | 0, s => ([],s)
  | _+1, [] => ([],[])
  | n+1, c::xs =>
    if c = 13 ∧ xs.head? = some 10 then
      let rest := cut n xs.tail
      (13::10::rest.1,rest.2)
    else
      let rest := cut n xs
      (c::rest.1,rest.2)

theorem cut_rejoins (n : Nat) (s : Units) : (cut n s).1 ++ (cut n s).2 = s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons c xs =>
      by_cases pair : c = 13 ∧ xs.head? = some 10
      · obtain ⟨rfl,h⟩ := pair
        cases xs with
        | nil => simp at h
        | cons d ds => simp at h; subst d; simp [cut,ih]
      · simp [cut,pair,ih]

theorem cut_normalizes (n : Nat) (s : Units) :
    norm (cut n s).1 = (norm s).take n ∧ norm (cut n s).2 = (norm s).drop n := by
  induction n generalizing s with
  | zero => simp [cut,norm,scan]
  | succ n ih =>
    cases s with
    | nil => simp [cut,norm,scan]
    | cons c xs =>
      by_cases pair : c = 13 ∧ xs.head? = some 10
      · obtain ⟨rfl,h⟩ := pair
        cases xs with
        | nil => simp at h
        | cons d ds =>
          simp at h; subst d
          simpa [cut,norm,scan] using ih ds
      · obtain ⟨left,right⟩ := ih xs
        have a : scan (decide (c = 13)) xs = norm xs := by
          by_cases h : c = 13
          · simpa [h] using start_regular xs (fun v => pair ⟨h,v⟩)
          · simp [h,norm]
        have b : scan (decide (c = 13)) (cut n xs).1 = norm (cut n xs).1 := by
          by_cases h : c = 13
          · have noLF : (cut n xs).1.head? ≠ some 10 := by
              intro head
              have full := cut_rejoins n xs
              cases e : (cut n xs).1 with
              | nil => simp [e] at head
              | cons d ds =>
                simp [e] at head
                exact pair ⟨h,by rw [← full,e]; simpa using head⟩
            simpa [h] using start_regular _ noLF
          · simp [h,norm]
        simp only [cut,pair, norm,scan,Bool.false_and,Bool.false_eq_true,ite_false,
          List.singleton_append,a,b,List.take_succ_cons,List.drop_succ_cons,List.cons.injEq,true_and]
        exact ⟨left,right⟩

private def crlfCount (prev : Bool) : Units → Nat
  | [] => 0
  | c :: xs => (if prev && decide (c = 10) then 1 else 0) + crlfCount (decide (c = 13)) xs

private theorem scan_length (prev : Bool) (s : Units) :
    (scan prev s).length + crlfCount prev s = s.length := by
  induction s generalizing prev with
  | nil => rfl
  | cons c xs ih =>
    have tail := ih (decide (c = 13))
    cases h : prev && decide (c = 10) <;> simp [scan,crlfCount,h] <;> omega

/-- At an in-bounds normalized offset, the source index is the offset plus
    exactly the number of CRLF pairs consumed in the original prefix. -/
theorem original_offset (n : Nat) (s : Units) (bound : n ≤ (norm s).length) :
    (cut n s).1.length = n + crlfCount false (cut n s).1 := by
  have hn := congrArg List.length (cut_normalizes n s).1
  have total := scan_length false (cut n s).1
  change (norm _).length + _ = _ at total
  rw [List.length_take,Nat.min_eq_left bound] at hn
  omega

inductive Ending | lf | cr | crlf deriving DecidableEq

def render (e : Ending) (s : Units) : Units :=
  s.flatMap fun c => if c = 10 then match e with | .lf => [10] | .cr => [13] | .crlf => [13,10] else [c]

private theorem render_clean (e : Ending) (s : Units) (clean : 13 ∉ s) :
    norm (render e s) = s := by
  have aux (xs : Units) (h : 13 ∉ xs) (prev : Bool) (hp : prev = false ∨ e = .cr ∨ e = .crlf) :
      scan prev (render e xs) = xs := by
    induction xs generalizing prev with
    | nil => rfl
    | cons c xs ih =>
      have hc : c ≠ 13 := fun eq => h (by simp [eq])
      have ht : 13 ∉ xs := fun mem => h (List.mem_cons_of_mem _ mem)
      by_cases lf : c = 10
      · subst c
        cases e <;> cases prev <;> simp_all [render,scan]
      · have rest := ih ht false (Or.inl rfl)
        simpa [render,lf,scan,hc] using congrArg (List.cons c) rest
  exact aux s clean false (Or.inl rfl)

/-- Pushes the source's corrective LF only at a newly formed CR/LF seam. -/
def stitch (prev : Bool) : List Units → Units
  | [] => []
  | [] :: rest => stitch prev rest
  | (c::cs) :: rest =>
    (if Pure.peSeam prev (decide (c = 10)) then [10] else []) ++ (c::cs) ++
      stitch (lastCR prev (c::cs)) rest

theorem stitch_normalizes (prev : Bool) (parts : List Units) :
    scan prev (stitch prev parts) = parts.flatMap norm := by
  induction parts generalizing prev with
  | nil => rfl
  | cons p parts ih =>
    cases p with
    | nil => simpa [stitch,norm,scan] using ih prev
    | cons c cs =>
      cases prev <;> by_cases lf : c = 10 <;>
        simp [stitch,Pure.peSeam,lf,scan_append,ih,scan,norm,lastCR]

theorem piece_kept_verbatim (prev : Bool) (parts : List Units) (p : Units) (mem : p ∈ parts) :
    ∃ before after, stitch prev parts = before ++ p ++ after := by
  induction parts generalizing prev with
  | nil => simp at mem
  | cons head rest ih =>
    rcases List.mem_cons.mp mem with direct | tail
    · subst p
      cases head with
      | nil => exact ⟨[],stitch prev rest,rfl⟩
      | cons c cs => exact ⟨_,_,rfl⟩
    · obtain ⟨left,right,h⟩ := ih (lastCR prev head) tail
      cases head with
      | nil => exact ⟨left,right,h⟩
      | cons c cs =>
        refine ⟨(if Pure.peSeam prev (decide (c = 10)) then [10] else []) ++ (c::cs) ++ left,right,?_⟩
        simp only [stitch,h,List.append_assoc]

structure Gap where
  keep : Nat
  remove : Nat
  insert : Units

/-- keep is the current match's start minus the preceding match's end in
    the normalized file. remove is the normalized match length. -/
def normalizedEdit (s : Units) : List Gap → Units
  | [] => s
  | g::gs => s.take g.keep ++ g.insert ++ normalizedEdit ((s.drop g.keep).drop g.remove) gs

def pieces (endingAt : Nat → Ending) (pos : Nat) (s : Units) : List Gap → List Units
  | [] => [s]
  | g::gs =>
    let kept := cut g.keep s
    let removed := cut g.remove kept.2
    let start := pos + kept.1.length
    kept.1 :: render (endingAt start) g.insert :: pieces endingAt (start + removed.1.length) removed.2 gs

theorem write_matches_normalized_edit (endingAt : Nat → Ending) (pos : Nat) (s : Units) (gs : List Gap)
    (clean : ∀ g ∈ gs, 13 ∉ g.insert) :
    norm (stitch false (pieces endingAt pos s gs)) = normalizedEdit (norm s) gs := by
  change scan false _ = _
  rw [stitch_normalizes]
  induction gs generalizing s pos with
  | nil => simp [pieces,normalizedEdit]
  | cons g gs ih =>
    have hg := clean g (by simp)
    have ht : ∀ e ∈ gs, 13 ∉ e.insert := fun e hm => clean e (List.mem_cons_of_mem _ hm)
    simp [pieces,normalizedEdit,render_clean _ _ hg,ih _ _ ht,(cut_normalizes ..).1,(cut_normalizes ..).2,
      List.append_assoc]

def endingAt (s : Units) (off : Nat) : Ending :=
  let next := ((s.drop off).findIdx? (· == 10)).map (off + ·)
  let prev := ((s.take (off+1)).zipIdx.reverse.find? (fun x => x.1 == 10)).map Prod.snd
  match next.orElse (fun _ => prev) with
  | none => if 13 ∈ s then .cr else .lf
  | some n => if n > 0 && s[n-1]? == some 13 then .crlf else .lf

structure Replacement where
  start : Nat
  size : Nat
  insert : Units
  deriving Repr

def offsets (pos : Nat) : List Gap → List Replacement
  | [] => []
  | g :: gs => ⟨pos+g.keep,g.remove,g.insert⟩ :: offsets (pos+g.keep+g.remove) gs

def gaps (pos : Nat) : List Replacement → Option (List Gap)
  | [] => some []
  | r :: rs => do
    guard (!Pure.peOverlap pos 0 r.start)
    let rest ← gaps (r.start+r.size) rs
    return ⟨r.start-pos,r.size,r.insert⟩ :: rest

theorem checked_offsets (pos : Nat) (rs : List Replacement) (gs : List Gap) (ok : gaps pos rs = some gs) :
    offsets pos gs = rs := by
  induction rs generalizing pos gs with
  | nil => simp [gaps] at ok; subst gs; rfl
  | cons r rs ih =>
    by_cases next : pos ≤ r.start
    · have no := show Pure.peOverlap pos 0 r.start = false by simp [Pure.peOverlap,next]
      cases h : gaps (r.start+r.size) rs with
      | none => simp [gaps,no,h] at ok
      | some tail =>
        simp [gaps,no,h] at ok
        subst gs
        simp [offsets,Nat.add_sub_of_le next,ih _ _ h]
    · have yes := show Pure.peOverlap pos 0 r.start = true by simp [Pure.peOverlap]; omega
      simp [gaps,yes] at ok

/-- The source applies replacements from right to left to its LF-normalized
    base before computing the displayed diff. -/
def reverseApply (s : Units) : List Replacement → Units
  | [] => s
  | r :: rs =>
    let later := reverseApply s rs
    later.take r.start ++ r.insert ++ later.drop (r.start+r.size)

def fits (size : Nat) : List Gap → Prop
  | [] => True
  | g :: gs => g.keep + g.remove ≤ size ∧ fits (size-g.keep-g.remove) gs

theorem reverse_agrees (pre s : Units) (gs : List Gap) (bound : fits s.length gs) :
    reverseApply (pre ++ s) (offsets pre.length gs) = pre ++ normalizedEdit s gs := by
  induction gs generalizing pre s with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨limit,tail⟩ := bound
    let a := s.take g.keep
    let b := (s.drop g.keep).take g.remove
    let c := (s.drop g.keep).drop g.remove
    have alen : a.length = g.keep := by simp [a]; omega
    have blen : b.length = g.remove := by simp [b]; omega
    have rest : fits c.length gs := by simpa [c,Nat.sub_sub] using tail
    have orig : (pre ++ a ++ b) ++ c = pre ++ s := by simp [a,b,c,List.append_assoc]
    have step := ih (pre ++ a ++ b) c rest
    rw [orig] at step
    simp only [List.length_append,alen,blen] at step
    change (reverseApply (pre ++ s) _).take (pre.length+g.keep) ++ g.insert ++
      (reverseApply (pre ++ s) _).drop (pre.length+g.keep+g.remove) = _
    rw [step]
    have ab : pre.length+g.keep = (pre ++ a).length := by simp [alen]
    have abc : pre.length+g.keep+g.remove = (pre ++ a ++ b).length := by simp [alen,blen,Nat.add_assoc]
    rw [abc, ab, List.drop_left]
    rw [List.append_assoc (pre ++ a),List.take_left]
    simp [normalizedEdit,a,c,List.append_assoc]

def written (raw : Units) (gs : List Gap) :=
  if raw = norm raw then reverseApply raw (offsets 0 gs)
  else stitch false (pieces (endingAt raw) 0 raw gs)

private theorem clean_norm (p : Bool) (s : Units) : 13 ∉ scan p s := by
  induction s generalizing p with
  | nil => simp [scan]
  | cons x xs ih => by_cases isCR : x = 13 <;> cases p <;> by_cases lf : x = 10 <;> simp_all [scan] <;> omega

private theorem unchanged_clean (s : Units) (h : 13 ∉ s) : norm s = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≠ 13 := fun eq => h (by simp [eq])
    have ht : 13 ∉ xs := fun mem => h (List.mem_cons_of_mem _ mem)
    simpa [norm,scan,hx] using congrArg (List.cons x) (ih ht)

theorem normalized_write_equals_diff_input (raw : Units) (rs : List Replacement) (gs : List Gap)
    (checked : gaps 0 rs = some gs) (bound : fits (norm raw).length gs)
    (clean : ∀ g ∈ gs, 13 ∉ g.insert) :
    norm (written raw gs) = reverseApply (norm raw) rs := by
  have eq := reverse_agrees [] (norm raw) gs bound
  simp only [List.nil_append,List.length_nil,checked_offsets 0 rs gs checked] at eq
  rw [eq]
  have same := write_matches_normalized_edit (endingAt raw) 0 raw gs clean
  unfold written
  split
  · rename_i h
    conv_lhs => rw [h,checked_offsets 0 rs gs checked,eq]
    apply unchanged_clean
    rw [← same]
    exact clean_norm _ _
  · exact same

/-- From the return of generateEditDiff inside the edit's mutation queue.
    The first poll precedes content reconstruction, the second follows the
    awaited UTF-8 write. The notice counts submitted edits, including when
    fuzzy matching merged several replacements into one line group. -/
structure Settlement where
  request : Option (String × Units)
  notice : Option String
  deriving BEq

def finish (absolute display : String) (count : Nat) (bom raw : Units) (gs : List Gap)
    (before returned after : Bool) : Settlement :=
  if before then ⟨none,none⟩ else
    ⟨some (absolute,bom ++ written raw gs),
     if returned && !after then some (PiEditSpliceData.msg0 ++ toString count ++
       PiEditSpliceData.msg1 ++ display ++ PiEditSpliceData.msg2) else none⟩

theorem report_evidence (absolute display : String) (count : Nat) (bom raw : Units) (gs : List Gap)
    (before returned after : Bool) (msg : String)
    (ack : (finish absolute display count bom raw gs before returned after).notice = some msg)
    (rs : List Replacement) (checked : gaps 0 rs = some gs) (bound : fits (norm raw).length gs)
    (clean : ∀ g ∈ gs, 13 ∉ g.insert) :
    before = false ∧ returned = true ∧ after = false ∧
    msg = "Successfully replaced " ++ toString count ++ " block(s) in " ++ display ++ "." ∧
    ∃ text, (finish absolute display count bom raw gs before returned after).request = some (absolute,bom ++ text) ∧
      norm text = reverseApply (norm raw) rs := by
  cases before <;> cases returned <;> cases after <;>
    simp [finish,PiEditSpliceData.msg0,PiEditSpliceData.msg1,PiEditSpliceData.msg2] at ack
  subst msg
  exact ⟨rfl,rfl,rfl,rfl,written raw gs,rfl,normalized_write_equals_diff_input raw rs gs checked bound clean⟩

theorem abort_after_write (absolute display : String) (count : Nat) (bom raw : Units) (gs : List Gap) :
    finish absolute display count bom raw gs false true true = ⟨some (absolute,bom ++ written raw gs),none⟩ := rfl

end HarnessSecurity.PiEditSplice
