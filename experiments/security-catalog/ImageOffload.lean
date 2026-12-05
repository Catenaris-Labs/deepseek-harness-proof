import SurfaceRewrite
import «ImageOffloadProgram.types»

namespace HarnessSecurity.ImageOffload
open Lean Fork SurfaceRewrite

def mark (b : Json) := b.setObjVal! "offloaded" (.bool true)

def selected (ordinal : Nat) (wanted : List Nat) :=
  Pure.imgOffSelected ordinal ((wanted.head?.map Int.ofNat).getD (-1))

/-- Walk message.content in order. Each immediate image consumes an ordinal,
    including a previously marked image. Nested blocks are opaque to this loop. -/
def scan (ordinal : Nat) (wanted : List Nat) : List Json → Option (List Json)
  | [] => if Pure.imgOffIncomplete 0 wanted.length then none else some []
  | b :: bs => do
    if b == .null then none else
    if Pure.imgOffImage (kind b) then
      if selected ordinal wanted then
        if (val b "offloaded").getBool?.toOption == some true then none else
          return mark b :: (← scan (ordinal+1) wanted.tail bs)
      else return b :: (← scan (ordinal+1) wanted bs)
    else return b :: (← scan ordinal wanted bs)

def projectMessage (m : Json) (wanted : List Nat) : Option Json := do
  let content ← (val m "content").getArr?.toOption
  let out ← scan 0 wanted content.toList
  return m.setObjVal! "content" (.arr out.toArray)

/-- A successful scan matches the requested image occurrences precisely. -/
inductive Trace : Nat → List Nat → List Json → List Json → Prop where
  | done (n) : Trace n [] [] []
  | other (h : kind b ≠ "image") (rest : Trace n ws bs out) :
      Trace n ws (b :: bs) (b :: out)
  | skip (h : kind b = "image") (later : ws.head? ≠ some n) (rest : Trace (n+1) ws bs out) :
      Trace n ws (b :: bs) (b :: out)
  | change (h : kind b = "image") (fresh : val b "offloaded" ≠ .bool true)
      (rest : Trace (n+1) ws bs out) : Trace n (n::ws) (b::bs) (mark b::out)

private theorem selected_iff (n : Nat) (ws : List Nat) : selected n ws = true ↔ ws.head? = some n := by
  cases ws <;> simp [selected,Pure.imgOffSelected,eq_comm]

theorem scan_trace (bs out : List Json) (n : Nat) (ws : List Nat)
    (ok : scan n ws bs = some out) : Trace n ws bs out := by
  induction bs generalizing out n ws with
  | nil =>
    cases ws with
    | nil =>
      simp [scan,Pure.imgOffIncomplete] at ok
      subst out
      exact .done n
    | cons x xs =>
      simp [scan,Pure.imgOffIncomplete] at ok
      omega
  | cons b bs ih =>
    by_cases nullBlock : b == Json.null
    · simp [scan,nullBlock] at ok
    · by_cases image : kind b = "image"
      · by_cases hit : selected n ws = true
        · have hd := (selected_iff n ws).mp hit
          cases ws with
          | nil => simp at hd
          | cons key keys =>
            simp only [List.head?_cons,Option.some.injEq] at hd
            subst key
            by_cases marked : (val b "offloaded").getBool?.toOption == some true
            · simp [scan,nullBlock,Pure.imgOffImage,image,hit,marked] at ok
            · simp [scan,nullBlock,Pure.imgOffImage,image,hit,marked] at ok
              obtain ⟨tail,run,eq⟩ := Option.bind_eq_some_iff.mp ok
              have same := Option.some.inj eq
              subst out
              exact .change image (fun eq => marked (by rw [eq]; decide)) (ih _ _ _ run)
        · simp [scan,nullBlock,Pure.imgOffImage,image,hit] at ok
          obtain ⟨tail,run,eq⟩ := Option.bind_eq_some_iff.mp ok
          have same := Option.some.inj eq
          subst out
          exact .skip image (fun h => hit ((selected_iff ..).mpr h)) (ih _ _ _ run)
      · simp [scan,nullBlock,Pure.imgOffImage,image] at ok
        obtain ⟨tail,run,eq⟩ := Option.bind_eq_some_iff.mp ok
        have same := Option.some.inj eq
        subst out
        exact .other image (ih _ _ _ run)

theorem message_changes_only_content (m out : Json) (ws : List Nat)
    (ok : projectMessage m ws = some out) :
    ∃ before after, (val m "content").getArr?.toOption = some before ∧
      Trace 0 ws before.toList after ∧ out = m.setObjVal! "content" (.arr after.toArray) := by
  obtain ⟨before,arr,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨after,done,eq⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨before,after,arr,scan_trace _ _ _ _ done,(Option.some.inj eq).symm⟩

abbrev Messages := Nat → Option Json

structure State where
  nodes : List Node := []
  messages : Messages := fun _ => none

def sourceMessage (node : Node) :=
  if node.tag == "user/message" then node.payload else val node.payload "message"

def render (s : State) (node : Node) : Option Json :=
  (s.messages node.seq).orElse fun _ =>
    if node.tag == "user/message" || node.tag == "tool/result" then some (sourceMessage node)
    else if ["system/message","developer/message","assistant/message"].contains node.tag &&
      !(arr (val (sourceMessage node) "content")).isEmpty then some (sourceMessage node)
    else none

def canonical (j : Json) : Option Nat := do
  let n ← j.getNat?.toOption
  guard (n ≤ 9007199254740991)
  return n

structure Edit where
  seq : Nat
  content : Json
  deriving Inhabited

def one (s : State) (t : Json) : Option Edit := do
  let fields ← t.getObj?.toOption
  guard (fields.size == 2)
  let seq ← canonical (val t "seq")
  let nums ← (val t "imageIndexes").getArr?.toOption
  let indexes ← nums.toList.mapM canonical
  guard (!indexes.isEmpty && decide (indexes.Pairwise (· < ·)))
  let node ← s.nodes.find? (fun x => x.seq == seq)
  guard (!Pure.imgOffWrongTarget node.tag)
  let current := (s.messages seq).getD (sourceMessage node)
  let msg ← projectMessage current indexes
  return ⟨seq,msg⟩

theorem edit_authorized (s : State) (t : Json) (edit : Edit) (ok : one s t = some edit) :
    ∃ node ∈ s.nodes, node.seq = edit.seq ∧ (node.tag = "user/message" ∨ node.tag = "tool/result") ∧
      ∃ indexes, indexes ≠ [] ∧ indexes.Pairwise (· < ·) ∧
        projectMessage ((s.messages edit.seq).getD (sourceMessage node)) indexes = some edit.content := by
  unfold one at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,seq,_,nums,_,indexes,_,_,order,node,found,_,tag,msg,changed,endEq⟩ := ok
  have eq : (⟨seq,msg⟩ : Edit) = edit := Option.some.inj endEq
  subst edit
  have mem := List.mem_of_find?_eq_some found
  have hitSeq :=  List.find?_some found
  have valid : !indexes.isEmpty && decide (indexes.Pairwise (· < ·)) := by
    by_contra bad
    simp_all [guard]
  have kindOK : node.tag = "user/message" ∨ node.tag = "tool/result" := by
    by_contra bad
    simp [not_or] at bad
    simp_all [guard,Pure.imgOffWrongTarget]
  exact ⟨node,mem,by simpa using hitSeq,kindOK,indexes,by simpa using (Bool.and_eq_true_iff.mp valid).1,
    of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2,changed⟩

/-- Build the entire batch before applying any edit. Duplicate target sequences
    reject the batch; all targets read the same incoming projection map. -/
def batch (s : State) (d : Json) (negativeZero : Bool) : Option (List Edit) := do
  let fields ← d.getObj?.toOption
  guard (fields.size == 1 && !negativeZero)
  let targets ← (val d "targets").getArr?.toOption
  guard (!targets.isEmpty)
  let edits ← targets.toList.mapM (one s)
  guard (decide (edits.map Edit.seq).Nodup)
  return edits

def applyEdits (old : Messages) (edits : List Edit) : Messages := fun seq =>
  ((edits.find? (fun edit => edit.seq == seq)).map Edit.content).orElse (fun _ => old seq)

theorem untargeted_message (old : Messages) (edits : List Edit) (q : Nat)
    (untouched : q ∉ edits.map Edit.seq) : applyEdits old edits q = old q := by
  have absent : edits.find? (fun e => e.seq == q) = none := by
    apply List.find?_eq_none.mpr
    intro e mem
    simpa using (fun eq => untouched (List.mem_map.mpr ⟨e,mem,eq⟩) : e.seq ≠ q)
  simp [applyEdits,absent]

private theorem source_of_map (s : State) (xs : List Json) (edits : List Edit) (e : Edit)
    (ok : xs.mapM (one s) = some edits) (mem : e ∈ edits) :
    ∃ t ∈ xs, one s t = some e := by
  induction xs generalizing edits with
  | nil =>
    have eq : [] = edits := Option.some.inj ok
    subst edits
    simp at mem
  | cons t xs ih =>
    simp only [List.mapM_cons] at ok
    obtain ⟨a,first,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rest,done,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨t,by simp,first⟩
    · obtain ⟨u,member,hit⟩ := ih _ done later
      exact ⟨u,List.mem_cons_of_mem _ member,hit⟩

theorem batch_authorized (s : State) (d : Json) (nz : Bool) (edits : List Edit)
    (ok : batch s d nz = some edits) :
    (edits.map Edit.seq).Nodup ∧ ∀ edit ∈ edits, ∃ t ∈ arr (val d "targets"), one s t = some edit := by
  unfold batch at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,ts,targets,_,_,es,mapped,_,distinct,eq⟩ := ok
  cases Option.some.inj eq
  constructor
  · by_contra bad
    simp [guard,bad] at distinct
  · intro edit mem
    simpa [arr,targets] using source_of_map s ts.toList _ edit mapped mem

theorem batch_preserves_other_rows (s : State) (d : Json) (nz : Bool) (edits : List Edit) (q : Nat)
    (ok : batch s d nz = some edits)
    (excluded : ∀ node ∈ s.nodes, node.seq = q → node.tag ≠ "user/message" ∧ node.tag ≠ "tool/result") :
    applyEdits s.messages edits q = s.messages q := by
  apply untargeted_message
  intro changed
  obtain ⟨edit,mem,eq⟩ := List.mem_map.mp changed
  obtain ⟨t,_,admit⟩ := (batch_authorized _ _ _ _ ok).2 edit mem
  obtain ⟨node,visible,target,tag,_⟩ := edit_authorized _ _ _ admit
  exact tag.elim (excluded node visible (target.trans eq)).1 (excluded node visible (target.trans eq)).2

/-- This profile installs the single callback in currentSessionMessageProjections.
    negativeTargets retains rows with -0 in target seq or imageIndexes. -/
def catalogContext (ctx : Context) (events : List Json) : Context :=
  {ctx with projection := fun i =>
    if events[i]?.any (fun e => kind e == "image/offload") then some true else none}

def stepEvent (ctx : Context) (negativeTargets : List Nat) (pos : Nat) (s : State) (e : Json) : Option State := do
  let a ← action ctx pos e
  let nodes ← step s.nodes a
  if kind e == "image/offload" then
    let edits ← batch s (data e) (negativeTargets.contains pos)
    return ⟨nodes, applyEdits s.messages edits⟩
  return {s with nodes}

/-- Any projection map entry changed by a replayed event has a visible, authorized
    source and is obtained by a successful image scan of its prior message. -/
theorem changed_message_source (ctx : Context) (zs : List Nat) (pos q : Nat) (s out : State)
    (e : Json) (ok : stepEvent ctx zs pos s e = some out) (changed : out.messages q ≠ s.messages q) :
    kind e = "image/offload" ∧ ∃ node ∈ s.nodes, node.seq = q ∧
      (node.tag = "user/message" ∨ node.tag = "tool/result") ∧ ∃ indexes msg,
        indexes ≠ [] ∧ indexes.Pairwise (· < ·) ∧ out.messages q = some msg ∧
        projectMessage ((s.messages q).getD (sourceMessage node)) indexes = some msg := by
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ns,_,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases off : kind e == "image/offload"
  · simp only [off,ite_true] at h
    obtain ⟨edits,accepted,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    cases found : edits.find? (fun edit => edit.seq == q) with
    | none => exact False.elim (changed (by simp [applyEdits,found]))
    | some edit =>
      have same : edit.seq = q := by simpa using List.find?_some found
      obtain ⟨t,_,admit⟩ := (batch_authorized _ _ _ _ accepted).2 edit (List.mem_of_find?_eq_some found)
      obtain ⟨node,mem,target,tag,ws,nonempty,sorted,done⟩ := edit_authorized _ _ _ admit
      exact ⟨by simpa using off,node,mem,target.trans same,tag,ws,edit.content,nonempty,sorted,
        by simp [applyEdits,found],by simpa [same] using done⟩
  · simp [off] at h
    subst out
    exact False.elim (changed rfl)

def history (ctx : Context) (negativeTargets : List Nat) (pos : Nat) (s : State) :
    List Json → Option State
  | [] => some s
  | e :: es => do
    let next ← stepEvent ctx negativeTargets pos s e
    history ctx negativeTargets (pos+1) next es

def stock (ctx : Context) (signs : List Nat) (events : List Json) :=
  history (catalogContext ctx events) signs 0 {} events

def transcript (s : State) := s.nodes.filterMap (render s)

private theorem step_structure (ctx : Context) (zs : List Nat) (pos : Nat) (s out : State) (e : Json)
    (ok : stepEvent ctx zs pos s e = some out) :
    ∃ a, action ctx pos e = some a ∧ step s.nodes a = some out.nodes := by
  obtain ⟨a,act,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ns,nodes,h⟩ := Option.bind_eq_some_iff.mp h
  by_cases off : kind e == "image/offload"
  · simp only [off,ite_true] at h
    obtain ⟨edits,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    exact ⟨a,act,nodes⟩
  · simp [off] at h
    subst out
    exact ⟨a,act,nodes⟩

theorem history_structure (ctx : Context) (zs : List Nat) (es : List Json) (pos : Nat) (s out : State)
    (ok : history ctx zs pos s es = some out) : runFrom ctx pos s.nodes es = some out.nodes := by
  induction es generalizing pos s with
  | nil =>
    have eq : s = out := Option.some.inj ok
    simp [runFrom,eq]
  | cons e es ih =>
    obtain ⟨next,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,act,nodes⟩ := step_structure _ _ _ _ _ _ one
    simpa [runFrom,act,nodes] using ih (pos+1) next rest

end HarnessSecurity.ImageOffload
