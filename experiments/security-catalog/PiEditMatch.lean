import PiEditSplice
import JsText
import PiEditMatchData
import «PiEditMatchProgram.types»

namespace HarnessSecurity.PiEditMatch
open PiEditSplice

structure Edit where
  old : Units
  newText : Units
  deriving BEq, Repr

def lfEdit (e : Edit) : Edit := ⟨norm e.old,norm e.newText⟩

/-- NFKC is supplied by the pinned JS runtime. All subsequent substitutions
    keep UTF-16 offsets and use the ranges read from the source expressions. -/
def fuzzy (nfkc : Units → Units) (s : Units) : Units :=
  let lines := (nfkc s).splitOnP (· == 10)
  let trimmed := lines.map fun line => (line.reverse.dropWhile JsText.whitespaceCode).reverse
  (List.intercalate [10] trimmed).map fun c => (PiEditMatchData.replacements.lookup c).getD c

def atOffset (s needle : Units) (i : Nat) : Bool :=
  decide (i + needle.length ≤ s.length) && (s.drop i).take needle.length == needle

def first (s needle : Units) : Option Nat := (List.range (s.length+1)).findIdx? (atOffset s needle)

theorem first_has_slice (s needle : Units) (i : Nat) (found : first s needle = some i) :
    i + needle.length ≤ s.length ∧ (s.drop i).take needle.length = needle := by
  obtain ⟨_,slice,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  simpa [atOffset] using slice

theorem first_is_leftmost (s needle : Units) (i j : Nat) (found : first s needle = some i) (prior : j < i) :
    atOffset s needle j = false := by
  obtain ⟨_,_,earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp found
  simpa using earlier j prior

/-- split(string) consumes a nonempty delimiter before continuing the scan.
    With an empty delimiter JS splits into single code units. -/
def count (s needle : Units) : Int :=
  if needle.isEmpty then (s.length : Int) - 1 else
    let (_,n) := (List.range (s.length+1)).foldl (fun (st : Nat × Nat) i =>
      if st.1 ≤ i ∧ atOffset s needle i then (i+needle.length,st.2+1) else st) (0,0)
    n

structure Found where
  index : Nat
  size : Nat
  usedFuzzy : Bool
  deriving Repr, BEq

def findText (f : Units → Units) (s needle : Units) : Option Found :=
  match first s needle with
  | some i => some ⟨i,needle.length,false⟩
  | none => (first (f s) (f needle)).map fun i => ⟨i,(f needle).length,true⟩

def needsFuzzy (f : Units → Units) (s : Units) (e : Edit) :=
  ((findText f s e.old).map Found.usedFuzzy).getD false

def locate (f : Units → Units) (base : Units) (e : Edit) : Option Replacement := do
  let m ← findText f base e.old
  guard (!Pure.emDuplicate (count (f base) (f e.old)))
  return ⟨m.index,m.size,e.newText⟩

theorem accepted_match (f : Units → Units) (base : Units) (e : Edit) (r : Replacement)
    (accepted : locate f base e = some r) :
    r.insert = e.newText ∧ count (f base) (f e.old) ≤ 1 ∧
    ((first base e.old = some r.start ∧ r.size = e.old.length) ∨
      (first base e.old = none ∧ first (f base) (f e.old) = some r.start ∧ r.size = (f e.old).length)) := by
  cases plain : first base e.old <;> cases fallback : first (f base) (f e.old) <;>
    by_cases duplicate : 1 < count (f base) (f e.old) <;>
    simp [locate,findText,plain,fallback,Pure.emDuplicate,duplicate] at accepted <;>
    subst r <;> simp_all

def collect (f : Units → Units) (base : Units) : List Edit → Option (List Replacement)
  | [] => some []
  | e :: es => do return (← locate f base e) :: (← collect f base es)

theorem collected_source (f : Units → Units) (base : Units) (es : List Edit) (rs : List Replacement)
    (ok : collect f base es = some rs) (r : Replacement) (member : r ∈ rs) :
    ∃ e ∈ es, locate f base e = some r := by
  induction es generalizing rs with
  | nil => simp [collect] at ok; subst rs; simp at member
  | cons e es ih =>
    cases h : locate f base e <;> cases rest : collect f base es <;> simp [collect,h,rest] at ok
    subst rs
    rcases List.mem_cons.mp member with eq | tail
    · subst r; exact ⟨e,by simp,h⟩
    · obtain ⟨edit,mem,hit⟩ := ih _ rest tail
      exact ⟨edit,List.mem_cons_of_mem _ mem,hit⟩

abbrev Span := Nat × Nat

def lines : Units → List Units
  | [] => []
  | c :: cs =>
    if c = 10 then [10] :: lines cs else
    match lines cs with | [] => [[c]] | l :: ls => (c :: l) :: ls

theorem joined_lines (s : Units) : (lines s).flatten = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    by_cases lf : c = 10
    · subst c; simp [lines,ih]
    · cases h : lines cs <;> simp [lines,lf,h] <;> simpa [h] using ih

def boundary (ls : List Units) (i : Nat) := ((ls.take i).flatten).length

private theorem boundary_mono (ls : List Units) {i j : Nat} (order : i ≤ j) :
    boundary ls i ≤ boundary ls j := by
  induction ls generalizing i j with
  | nil => simp [boundary]
  | cons x xs ih =>
    cases i with
    | zero => simp [boundary]
    | succ i => cases j with
      | zero => omega
      | succ j => simpa [boundary] using ih (Nat.le_of_succ_le_succ order)

private theorem boundary_limit (s : Units) (i : Nat) : boundary (lines s) i ≤ s.length := by
  calc boundary (lines s) i ≤ boundary (lines s) (max i (lines s).length) := boundary_mono _ (by omega)
       _ = s.length := by simp [boundary,List.take_of_length_le (Nat.le_max_right _ _),joined_lines]

def spans (s : Units) : List Span :=
  let ls := lines s
  (List.range ls.length).map fun i => (boundary ls i,boundary ls (i+1))

def lineRange (ls : List Span) (r : Replacement) : Option Span := do
  let start ← ls.findIdx? fun l => l.1 ≤ r.start && r.start < l.2
  let last ← (ls.drop start).findIdx? fun l => r.start+r.size ≤ l.2
  return (start,start+last+1)

structure Group where
  lo : Nat
  hi : Nat
  rows : List Replacement

/-- A completed group is emitted once the next range starts on a
    disjoint line. Edits in the active group retain sorted match order. -/
def groups (ls : List Span) (active : Option Group) : List Replacement → Option (List Group)
  | [] => some active.toList
  | r :: rs => do
    let (lo,hi) ← lineRange ls r
    match active with
    | none => groups ls (some ⟨lo,hi,[r]⟩) rs
    | some g =>
      if Pure.emMerge lo g.hi then
        groups ls (some {g with hi := max g.hi hi,rows := g.rows ++ [r]}) rs
      else return g :: (← groups ls (some ⟨lo,hi,[r]⟩) rs)

def groupEdit (orig base : List Units) (s : Units) (g : Group) : Replacement :=
  let i := boundary orig g.lo
  let j := boundary orig g.hi
  let k := boundary base g.lo
  let l := boundary base g.hi
  let relative := g.rows.map fun r => {r with start := r.start-k, size := (r.start+r.size-k)-(r.start-k)}
  ⟨i,j-i,reverseApply ((s.drop k).take (l-k)) relative⟩

def widen (s base : Units) (rs : List Replacement) : Option (List Replacement) := do
  guard ((lines s).length == (lines base).length)
  let gs ← groups (spans base) none rs
  return gs.map (groupEdit (lines s) (lines base) base)

def sortByOffset (rs : List Replacement) := rs.mergeSort fun a b => a.start ≤ b.start

structure Decision where
  fuzzyBase : Bool
  matched : List Replacement
  effective : List Replacement
  newContent : Units

private def effectiveRows (s base : Units) (useFuzzy : Bool) (sorted : List Replacement) :=
  if useFuzzy then widen s base sorted else some sorted

/-- Input is the same LF-normalized file passed by edit.execute. Failures
    project to none. Overlap is checked before widening to original lines. -/
def plan (f : Units → Units) (s : Units) (input : List Edit) : Option Decision := do
  let es := input.map lfEdit
  guard (!es.any (fun e => e.old.isEmpty))
  let useFuzzy := es.any (needsFuzzy f s)
  let base := if useFuzzy then f s else s
  let ms ← collect f base es
  let sorted := sortByOffset ms
  let _ ← gaps 0 sorted
  let rs ← effectiveRows s base useFuzzy sorted
  let out := reverseApply s rs
  guard (out != s)
  return ⟨useFuzzy,sorted,rs,out⟩

private def cleanRows (rows : List Replacement) := ∀ r ∈ rows, 13 ∉ r.insert

private def legal (limit pos : Nat) : List Replacement → Prop
  | [] => True
  | r :: rs => pos ≤ r.start ∧ r.start+r.size ≤ limit ∧ 13 ∉ r.insert ∧ legal limit (r.start+r.size) rs

private theorem certified_gaps (limit pos : Nat) (rs : List Replacement) (valid : legal limit pos rs) :
    ∃ gs, gaps pos rs = some gs ∧ fits (limit-pos) gs ∧ ∀ g ∈ gs, 13 ∉ g.insert := by
  induction rs generalizing pos with
  | nil => exact ⟨[],rfl,True.intro,by simp⟩
  | cons r rs ih =>
    obtain ⟨ordered,bound,clean,tail⟩ := valid
    obtain ⟨gs,ok,ft,ct⟩ := ih _ tail
    have overlap : Pure.peOverlap pos 0 r.start = false := by simp [Pure.peOverlap,ordered]
    refine ⟨⟨r.start-pos,r.size,r.insert⟩::gs,by simp [gaps,overlap,ok],⟨by dsimp; omega,?_⟩,?_⟩
    · change fits (limit-pos-(r.start-pos)-r.size) gs
      convert ft using 1; omega
    · intro g mem; rcases List.mem_cons.mp mem with rfl | tail
      · exact clean
      · exact ct _ tail

private theorem bounded_checked (limit pos : Nat) (rs : List Replacement) (gs : List Gap)
    (ok : gaps pos rs = some gs) (bound : ∀ r ∈ rs, r.start+r.size ≤ limit ∧ 13 ∉ r.insert) :
    legal limit pos rs := by
  induction rs generalizing pos gs with
  | nil => trivial
  | cons r rs ih =>
    cases overlaps : Pure.peOverlap pos 0 r.start
    · have ordered : pos ≤ r.start := by simpa [Pure.peOverlap] using overlaps
      cases tail : gaps (r.start+r.size) rs with
      | none => simp [gaps,overlaps,tail] at ok
      | some later => exact ⟨ordered,(bound r (by simp)).1,(bound r (by simp)).2,
          ih _ later tail (fun x hx => bound x (List.mem_cons_of_mem _ hx))⟩
    · simp [gaps,overlaps] at ok

private theorem clean_reverse (s : Units) (rs : List Replacement) (hs : 13 ∉ s) (h : cleanRows rs) :
    13 ∉ reverseApply s rs := by
  induction rs with
  | nil => exact hs
  | cons r rs ih =>
    have t := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa [reverseApply,List.mem_append] using
      And.intro (fun x => t (List.mem_of_mem_take x))
        (And.intro (h r (by simp)) (fun x => t (List.mem_of_mem_drop x)))

private theorem line_bounds (ls : List Span) (r : Replacement) (lo hi : Nat)
    (ok : lineRange ls r = some (lo,hi)) : lo < hi ∧ hi ≤ ls.length := by
  cases sa : ls.findIdx? (fun l => decide (l.1 ≤ r.start) && decide (r.start < l.2)) with
  | none => simp [lineRange,sa] at ok
  | some a =>
    cases sb : (ls.drop a).findIdx? (fun l => decide (r.start+r.size ≤ l.2)) with
    | none => simp [lineRange,sa,sb] at ok
    | some b =>
      simp [lineRange,sa,sb] at ok
      have ha := (List.findIdx?_eq_some_iff_findIdx_eq.mp sa).1
      have hb := (List.findIdx?_eq_some_iff_findIdx_eq.mp sb).1
      simp only [List.length_drop] at hb
      omega

private def good (n pos : Nat) (g : Group) := pos ≤ g.lo ∧ g.lo < g.hi ∧ g.hi ≤ n ∧ cleanRows g.rows

private def chain (n pos : Nat) : List Group → Prop
  | [] => True
  | g :: gs => good n pos g ∧ chain n g.hi gs

private theorem grouped (ls : List Span) (pos : Nat) (active : Option Group) (rs : List Replacement)
    (initial : active = none → pos = 0) (valid : ∀ g ∈ active, good ls.length pos g) (clean : cleanRows rs) (out : List Group)
    (ok : groups ls active rs = some out) : chain ls.length pos out := by
  induction rs generalizing pos active out with
  | nil =>
    cases active with
    | none => simp [groups] at ok; subst out; trivial
    | some g => simp [groups] at ok; subst out; exact ⟨valid g rfl,True.intro⟩
  | cons r rs ih =>
    have hr := clean r (by simp)
    have ht : cleanRows rs := fun x hx => clean x (List.mem_cons_of_mem _ hx)
    cases span : lineRange ls r with
    | none => simp [groups,span] at ok
    | some range =>
      rcases range with ⟨lo,hi⟩
      obtain ⟨order,limit⟩ := line_bounds ls r lo hi span
      cases active with
      | none =>
        -- There is no previous group at the initial position zero.
        simp [groups,span] at ok
        obtain rfl := initial rfl
        apply ih 0 _ (by simp) (fun g mem => ?_) ht _ ok
        cases mem; exact ⟨by omega,order,limit,by simpa [cleanRows] using hr⟩
      | some g =>
        obtain ⟨pg,gh,gn,gc⟩ := valid g rfl
        cases joins : Pure.emMerge lo g.hi
        · have later : g.hi ≤ lo := by simpa [Pure.emMerge] using joins
          cases tail : groups ls (some ⟨lo,hi,[r]⟩) rs with
          | none => simp [groups,span,joins,tail] at ok
          | some ts =>
            simp [groups,span,joins,tail] at ok; subst out
            refine ⟨⟨pg,gh,gn,gc⟩,ih g.hi _ (by simp) (fun x hx => ?_) ht _ tail⟩
            cases hx; exact ⟨later,order,limit,by simpa [cleanRows] using hr⟩
        · simp [groups,span,joins] at ok
          apply ih pos _ (by simp) (fun x hx => ?_) ht _ ok
          cases hx; refine ⟨pg,by dsimp; omega,by dsimp; omega,?_⟩
          intro row mem
          rcases List.mem_append.mp mem with mem | mem
          · exact gc _ mem
          · obtain rfl := List.mem_singleton.mp mem; exact hr

private theorem widened_legal (s base : Units) (rs out : List Replacement) (clean : cleanRows rs)
    (cb : 13 ∉ base) (ok : widen s base rs = some out) : legal s.length 0 out := by
  cases eqLen : ((lines s).length == (lines base).length) <;>
    cases h : groups (spans base) none rs <;> simp [widen,eqLen,h] at ok
  subst out
  rename_i gs
  have ordered := grouped (spans base) 0 none rs (by simp) (by simp) clean gs h
  have build (pos : Nat) (xs : List Group) (hc : chain (spans base).length pos xs) :
      legal s.length (boundary (lines s) pos) (xs.map (groupEdit (lines s) (lines base) base)) := by
    induction xs generalizing pos with
    | nil => trivial
    | cons g xs ih =>
      obtain ⟨⟨pg,gh,_,gc⟩,tail⟩ := hc
      have ord := boundary_mono (lines s) pg
      have last := boundary_mono (lines s) (Nat.le_of_lt gh)
      have endeq := Nat.add_sub_of_le last
      simp only [List.map_cons,legal,groupEdit,endeq]
      refine ⟨ord,boundary_limit _ _,clean_reverse _ _ (fun hx => cb (List.mem_of_mem_drop (List.mem_of_mem_take hx))) ?_,ih _ tail⟩
      intro row mem
      obtain ⟨x,inG,rfl⟩ := List.mem_map.mp mem
      exact gc x inG
  simpa [boundary] using build 0 gs ordered


private def edits (input : List Edit) := input.map lfEdit
private def mode (f : Units → Units) (s : Units) (input : List Edit) :=
  (edits input).any (needsFuzzy f s)
private def baseFor (f : Units → Units) (s : Units) (input : List Edit) :=
  if mode f s input then f s else s

private theorem decision_facts (f : Units → Units) (s : Units) (input : List Edit) (d : Decision)
    (ok : plan f s input = some d) :
    d.fuzzyBase = mode f s input ∧
    ∃ ms gs, collect f (baseFor f s input) (edits input) = some ms ∧ d.matched = sortByOffset ms ∧
      gaps 0 d.matched = some gs ∧
      (if d.fuzzyBase then widen s (baseFor f s input) d.matched else some d.matched) = some d.effective ∧
      d.newContent = reverseApply s d.effective ∧ d.newContent ≠ s := by
  change (do
    guard (!(edits input).any (fun e => e.old.isEmpty))
    let ms ← collect f (baseFor f s input) (edits input)
    let _ ← gaps 0 (sortByOffset ms)
    let rs ← effectiveRows s (baseFor f s input) (mode f s input) (sortByOffset ms)
    let out := reverseApply s rs
    guard (out != s)
    return ⟨mode f s input,sortByOffset ms,rs,out⟩) = some d at ok
  cases empty : (edits input).any (fun e => e.old.isEmpty)
  · cases hm : collect f (baseFor f s input) (edits input) with
    | none => simp [empty,hm] at ok
    | some ms =>
      cases hg : gaps 0 (sortByOffset ms) with
      | none => simp [empty,hm,hg] at ok
      | some gs =>
        cases hw : effectiveRows s (baseFor f s input) (mode f s input) (sortByOffset ms) with
        | none => simp [empty,hm,hg,hw] at ok
        | some rs =>
          by_cases identical : reverseApply s rs = s
          · simp [empty,hm,hg,hw,identical] at ok
          · simp [empty,hm,hg,hw,identical] at ok
            subst d; exact ⟨rfl,ms,gs,rfl,rfl,hg,hw,rfl,identical⟩
  · simp [empty] at ok

theorem match_origin (f : Units → Units) (s : Units) (input : List Edit) (d : Decision)
    (ok : plan f s input = some d) (r : Replacement) (member : r ∈ d.matched) :
    ∃ e ∈ input, let base := if d.fuzzyBase then f s else s
      r.insert = norm e.newText ∧ count (f base) (f (norm e.old)) ≤ 1 ∧
      ((first base (norm e.old) = some r.start ∧ r.size = (norm e.old).length) ∨
       (first base (norm e.old) = none ∧ first (f base) (f (norm e.old)) = some r.start ∧
         r.size = (f (norm e.old)).length)) := by
  obtain ⟨choice,ms,_,col,ordering,_,_,_,_⟩ := decision_facts f s input d ok
  rw [ordering] at member
  obtain ⟨edit,mem,hit⟩ := collected_source _ _ _ _ col r (List.mem_mergeSort.mp member)
  obtain ⟨e,em,rfl⟩ := List.mem_map.mp mem
  exact ⟨e,em,by simpa [choice,baseFor,lfEdit] using accepted_match _ _ _ _ hit⟩

/-- All geometry and insert-cleanliness obligations of the write theorem
    follow from the accepted plan. For a fuzzy base the Unicode normalization
    boundary is that the normalized file remains free of carriage returns. -/
theorem plan_to_write (f : Units → Units) (raw : Units) (input : List Edit) (d : Decision)
    (ok : plan f (norm raw) input = some d) (host : d.fuzzyBase = true → 13 ∉ f (norm raw)) :
    ∃ gs, gaps 0 d.effective = some gs ∧ fits (norm raw).length gs ∧
      (∀ g ∈ gs, 13 ∉ g.insert) ∧ norm (written raw gs) = d.newContent ∧ d.newContent ≠ norm raw := by
  let s := norm raw
  obtain ⟨choice,ms,gs,col,ordering,checked,effective,out,changed⟩ := decision_facts f s input d ok
  have inserts : cleanRows d.matched := by
    intro r mem
    obtain ⟨e,_,ins,_,_⟩ := match_origin f s input d ok r mem
    rw [ins]; exact clean_norm false _
  have valid : legal s.length 0 d.effective := by
    cases branch : d.fuzzyBase
    · have noFuzz : mode f s input = false := choice.symm.trans branch
      have same := Option.some.inj (by simpa [branch] using effective : some d.matched = some d.effective)
      rw [← same]
      apply bounded_checked _ _ _ _ checked
      intro r mem
      obtain ⟨e,em,_,_,alternatives⟩ := match_origin f s input d ok r mem
      simp only [branch,Bool.false_eq_true,ite_false] at alternatives
      rcases alternatives with ⟨found,sz⟩ | ⟨absent,found,sz⟩
      · exact ⟨sz ▸ (first_has_slice _ _ _ found).1,inserts r mem⟩
      · have h := List.any_eq_false.mp noFuzz (lfEdit e) (List.mem_map.mpr ⟨e,em,rfl⟩)
        simp [needsFuzzy,findText,lfEdit,absent,found] at h
    · have yes := choice.symm.trans branch
      apply widened_legal s (f s) d.matched d.effective inserts (host branch)
      simpa [branch,baseFor,yes] using effective
  obtain ⟨rows,found,bound,clean⟩ := certified_gaps s.length 0 d.effective valid
  refine ⟨rows,found,bound,clean,?_,changed⟩
  rw [out]
  exact normalized_write_equals_diff_input raw d.effective rows found bound clean

theorem matcher_to_report (f : Units → Units) (raw bom : Units) (input : List Edit) (d : Decision)
    (ok : plan f (norm raw) input = some d) (host : d.fuzzyBase = true → 13 ∉ f (norm raw))
    (absolute display msg : String) (before returned after : Bool) (gs : List Gap)
    (selected : gaps 0 d.effective = some gs)
    (ack : (finish absolute display input.length bom raw gs before returned after).notice = some msg) :
    returned = true ∧ after = false ∧
    ∃ text, (finish absolute display input.length bom raw gs before returned after).request =
      some (absolute,bom ++ text) ∧ norm text = d.newContent := by
  obtain ⟨rows,found,bound,clean,agreement,_⟩ := plan_to_write f raw input d ok host
  rw [selected] at found
  cases Option.some.inj found
  obtain ⟨pre,ret,late,_,_⟩ := report_evidence _ _ _ _ _ _ _ _ _ _ ack _ selected bound clean
  exact ⟨ret,late,written raw gs,by simp [finish,pre],agreement⟩

private theorem split_clean (s acc : Units) (hs : 13 ∉ s) (ha : 13 ∉ acc) :
    ∀ row ∈ List.splitOnPPrepend (· == 10) s acc, 13 ∉ row := by
  induction s generalizing acc with
  | nil => simpa [List.splitOnPPrepend] using ha
  | cons c cs ih =>
    have hc : c ≠ 13 := fun eq => hs (by simp [eq])
    have ht : 13 ∉ cs := fun mem => hs (List.mem_cons_of_mem _ mem)
    cases eq : c == 10
    · simpa [List.splitOnPPrepend,eq] using ih (c::acc) ht (by simp [Ne.symm hc,ha])
    · simp [List.splitOnPPrepend,eq,ha]
      exact ih [] ht (by simp)

private theorem join_clean (ls : List Units) (h : ∀ l ∈ ls, 13 ∉ l) : 13 ∉ List.intercalate [10] ls := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hl := h l (by simp)
    cases ls with
    | nil => simpa using hl
    | cons a as =>
      have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa [List.intercalate_cons_cons,List.mem_append,hl] using tail

theorem fuzzy_clean (nfkc : Units → Units) (s : Units) (host : 13 ∉ nfkc s) : 13 ∉ fuzzy nfkc s := by
  unfold fuzzy
  intro mem
  obtain ⟨c,member,eq⟩ := List.mem_map.mp mem
  cases hit : PiEditMatchData.replacements.lookup c with
  | none =>
    simp [hit] at eq; subst c
    apply join_clean _ _ member
    intro row hr
    obtain ⟨line,hline,rfl⟩ := List.mem_map.mp hr
    intro bad
    have hc := (List.dropWhile_sublist JsText.whitespaceCode).subset (List.mem_reverse.mp bad)
    exact split_clean (nfkc s) [] host (by simp) _ hline (List.mem_reverse.mp hc)
  | some v =>
    simp [hit] at eq; subst v
    obtain ⟨a,b,table,_⟩ := List.lookup_eq_some_iff.mp hit
    have safe : PiEditMatchData.replacements.all (fun kv => kv.2 != 13) = true := by decide
    have bad := List.all_eq_true.mp safe (c,13) (by rw [table]; simp)
    contradiction

/-- From successful file read. Argument/schema validation, path admission,
    and the queue are upstream. Failure to render the diff stops the write. -/
def afterRead (nfkc : Units → Units) (raw bom : Units) (input : List Edit) (path display : String)
    (diffReturned before returned after : Bool) : Settlement := Id.run do
  if input.isEmpty then return ⟨none,none⟩
  let some d := plan (fuzzy nfkc) (norm raw) input | return ⟨none,none⟩
  if !diffReturned then return ⟨none,none⟩
  return finish path display input.length bom raw ((gaps 0 d.effective).getD []) before returned after

theorem success_from_submitted_edits (nfkc : Units → Units) (raw bom : Units) (input : List Edit)
    (path display msg : String) (diffReturned before returned after : Bool)
    (host : 13 ∉ nfkc (norm raw))
    (ack : (afterRead nfkc raw bom input path display diffReturned before returned after).notice = some msg) :
    input ≠ [] ∧ diffReturned = true ∧ before = false ∧ returned = true ∧ after = false ∧
    msg = "Successfully replaced " ++ toString input.length ++ " block(s) in " ++ display ++ "." ∧
    ∃ d text, plan (fuzzy nfkc) (norm raw) input = some d ∧
      (afterRead nfkc raw bom input path display diffReturned before returned after).request = some (path,bom ++ text) ∧
      norm text = d.newContent ∧ d.newContent ≠ norm raw := by
  cases empty : input.isEmpty
  · cases h : plan (fuzzy nfkc) (norm raw) input with
    | none => simp [afterRead,empty,h] at ack
    | some d =>
      cases diffReturned
      · simp [afterRead,empty,h] at ack
      · obtain ⟨gs,converted,bound,clean,same,changed⟩ := plan_to_write _ _ _ _ h (fun _ => fuzzy_clean _ _ host)
        simp [afterRead,empty,h,converted] at ack
        obtain ⟨pre,done,late,notice,_⟩ := report_evidence _ _ _ _ _ _ _ _ _ _ ack _ converted bound clean
        exact ⟨by simpa using empty,rfl,pre,done,late,notice,d,written raw gs,rfl,
          by simp [afterRead,empty,h,converted,finish,pre],same,changed⟩
  · simp [afterRead,empty] at ack


theorem group_partition (ls : List Span) (active : Option Group) (rs : List Replacement)
    (out : List Group) (ok : groups ls active rs = some out) :
    out.flatMap Group.rows = active.toList.flatMap Group.rows ++ rs := by
  induction rs generalizing active out with
  | nil => simp [groups] at ok; subst out; simp
  | cons r rs ih =>
    cases h : lineRange ls r with
    | none => simp [groups,h] at ok
    | some range =>
      rcases range with ⟨lo,hi⟩
      cases active with
      | none =>
        simp [groups,h] at ok
        simpa using ih _ _ ok
      | some g =>
        cases same : Pure.emMerge lo g.hi
        · cases tail : groups ls (some ⟨lo,hi,[r]⟩) rs with
          | none => simp [groups,h,same,tail] at ok
          | some gs => simp [groups,h,same,tail] at ok; subst out
                       simpa using congrArg (g.rows ++ ·) (ih _ _ tail)
        · simp [groups,h,same] at ok
          simpa [List.append_assoc] using ih _ _ ok

theorem fuzzy_line_groups (f : Units → Units) (s : Units) (input : List Edit) (d : Decision)
    (ok : plan f s input = some d) (used : d.fuzzyBase = true) :
    (lines s).length = (lines (f s)).length ∧ ∃ bundles,
      groups (spans (f s)) none d.matched = some bundles ∧
      bundles.flatMap Group.rows = d.matched ∧
      d.effective = bundles.map (groupEdit (lines s) (lines (f s)) (f s)) := by
  obtain ⟨modeEq,_,_,_,_,_,selected,_,_⟩ := decision_facts f s input d ok
  have chosen := modeEq.symm.trans used
  have w : widen s (f s) d.matched = some d.effective := by simpa [used,baseFor,chosen] using selected
  cases same : ((lines s).length == (lines (f s)).length) <;>
    cases h : groups (spans (f s)) none d.matched <;> simp [widen,same,h] at w
  rename_i bs
  exact ⟨by simpa using same,bs,rfl,by simpa using group_partition _ _ _ _ h,w.symm⟩


end HarnessSecurity.PiEditMatch
