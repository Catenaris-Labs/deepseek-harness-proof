import DshAssemblySource
import «DshAssemblyProgram.types»
import JsText

namespace HarnessSecurity.DshBlockAssembly
open PiBody DshThinkingPrefix DshReplayEnvelope DshReplayWriter DshAssemblySource

inductive Edit where
  | start (tag : String)
  | delta (textKind : Bool) (piece : String)
  | call (id : String) (name : Option String) (args : String)
  | close (block : Value)

inductive Chunk where
  | part (index : String) (edit : Edit)
  | usage (value : Value)
  | finish (reason replay : Value)

structure Slot where
  tag : String
  text : String := ""
  id : Option String := none
  name : Option String := none
  args : String := ""
  closed : Option Value := none

def tag : Edit → String
  | .start t => t
  | .delta t _ => Pure.dasDelta t
  | .call .. => "tool-call"
  | .close b => stringVal (b.get "type")

def editOpen (p : Slot) : Edit → Slot
  | .start _ => p
  | .delta _ piece => {p with text := p.text ++ piece}
  | .call id name args =>
    {p with id := some id, name := (name.filter (!·.isEmpty)).orElse (fun _ => p.name), args := p.args ++ args}
  | .close b => {p with closed := some b}

def update (old : Option Slot) (e : Edit) : Slot :=
  let p := old.getD {tag := tag e}
  if p.closed.isSome then p else editOpen p e

/-- Keys are the canonical JavaScript number strings for chunk.index. Slot
    insertion order is tracked independently of this key's numeric value. -/
structure State where
  order : List String := []
  cells : String → Option Slot := fun _ => none
  usage : Value := .undef
  reason : Value := .obj [("kind",.str "stop")]
  replay : Value := .undef

def push (s : State) : Chunk → State
  | .part i e =>
    {s with order := if i ∈ s.order then s.order else s.order ++ [i],
            cells := fun j => if j = i then some (update (s.cells i) e) else s.cells j}
  | .usage u => {s with usage := u}
  | .finish r m => {s with reason := r, replay := m}

def consume (cs : List Chunk) (s : State := {}) := cs.foldl push s

def render (i : String) (p : Slot) := p.closed.orElse fun _ => openBlock p.tag p.text p.args i p.id p.name

def allBlocks (s : State) := s.order.mapM fun i => (s.cells i).bind (render i)

/-- Undo the repository's lossless UTF-16 embedding before JS trim classification. -/
def space (c : Char) := JsText.whitespaceCode (if c.toNat < 0xd800 then c.toNat else c.toNat - 0x800)

def visible (b : Value) := Pure.dasVisible (stringVal (b.get "type"))
  (!(stringVal (b.get "text")).toList.all space)

def fragment (i : String) (p : Slot) := (render i p).filter visible

def interrupted (s : State) := s.order.filterMap fun i => (s.cells i).bind (fragment i)

def kind (s : State) := stringVal (s.reason.get "kind")

def duplicate (body : List Value) :=
  let ids := (body.filter (fun b => stringVal (b.get "type") == "tool-call")).map (fun b => stringVal (b.get "id"))
  decide (¬ ids.Nodup)

theorem consistent (cs : List Chunk) :
    (consume cs).order.Nodup ∧ ∀ i, i ∈ (consume cs).order ↔ ((consume cs).cells i).isSome = true := by
  suffices ∀ s : State, s.order.Nodup → (∀ i, i ∈ s.order ↔ (s.cells i).isSome = true) →
      (consume cs s).order.Nodup ∧ ∀ i, i ∈ (consume cs s).order ↔ ((consume cs s).cells i).isSome = true by
    exact this {} (by simp) (by simp)
  induction cs with
  | nil => intro s h cells; exact ⟨h,cells⟩
  | cons c cs ih =>
    intro s h cells
    apply ih (push s c)
    · cases c with
      | usage | finish => exact h
      | part i e =>
        by_cases seen : i ∈ s.order
        · simpa [push,seen] using h
        · simp [push,seen,h,List.nodup_append]
          grind
    · intro j
      cases c with
      | usage | finish => exact cells j
      | part i e =>
        by_cases same : j = i
        · subst j; by_cases seen : i ∈ s.order <;> simp [push,seen]
        · by_cases seen : i ∈ s.order <;> simp [push,seen,same,cells]

def editAt (i : String) : Chunk → Option Edit
  | .part j e => if i = j then some e else none
  | _ => none

/-- Exact local history: edits to other stream indices, usage reports, and
    finish frames cannot supply any part of this slot's assembled content. -/
theorem slot_history (cs : List Chunk) (s : State) (i : String) :
    (consume cs s).cells i =
      (cs.filterMap (editAt i)).foldl (fun p e => some (update p e)) (s.cells i) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change (consume cs (push s c)).cells i = _
    rw [ih]
    cases c with
    | usage | finish => rfl
    | part j e => by_cases h : i = j <;> simp [push,editAt,h]

theorem order_prefix (cs : List Chunk) (s : State) :
    ∃ suffix, (consume cs s).order = s.order ++ suffix := by
  induction cs generalizing s with
  | nil => exact ⟨[],by simp [consume]⟩
  | cons c cs ih =>
    obtain ⟨tail,eq⟩ := ih (push s c)
    change ∃ _, (consume cs (push s c)).order = _
    rw [eq]
    cases c with
    | usage | finish => exact ⟨tail,rfl⟩
    | part i e =>
      by_cases seen : i ∈ s.order
      · exact ⟨tail,by simp [push,seen]⟩
      · exact ⟨i::tail,by simp [push,seen]⟩

theorem closed_stable (cs : List Chunk) (s : State) (i : String) (p : Slot)
    (atKey : s.cells i = some p) (closed : p.closed.isSome = true) : (consume cs s).cells i = some p := by
  induction cs generalizing s with
  | nil => exact atKey
  | cons c cs ih =>
    apply ih (push s c)
    cases c with
    | usage | finish => exact atKey
    | part j e => by_cases h : i = j <;> simp_all [push,update]

theorem first_close_wins (tail : List Chunk) (s : State) (i : String) (b : Value)
    (openSlot : ((s.cells i).bind Slot.closed) = none) :
    (((consume (.part i (.close b)::tail) s).cells i).bind (render i)) = some b := by
  let p := update (s.cells i) (.close b)
  have first : p.closed = some b := by
    cases eq : s.cells i with
    | none => simp [p,eq,update,editOpen]
    | some old =>
      have empty : old.closed = none := by simpa [eq] using openSlot
      simp [p,eq,update,empty,editOpen]
  have atKey : (push s (.part i (.close b))).cells i = some p := by simp [push,p]
  change ((consume tail (push s (.part i (.close b)))).cells i).bind (render i) = some b
  rw [closed_stable tail _ i p atKey (by simp [first])]
  simp [render,first]

/-- When complete assembly is defined, cancellation is exactly the stable-order
    filter of that entire body, regardless of whether each block was closed. -/
theorem interrupt_projection (s : State) (body : List Value) (ok : allBlocks s = some body) :
    interrupted s = body.filter visible := by
  let get := fun i => (s.cells i).bind (render i)
  have project (i : String) : (s.cells i).bind (fragment i) = (get i).filter visible := by
    cases eq : s.cells i <;> simp [get,eq,fragment]
  suffices ∀ (order : List String) (bs : List Value), order.mapM get = some bs →
      order.filterMap (fun i => (get i).filter visible) = bs.filter visible by
    simpa only [interrupted,project] using this s.order body ok
  intro order
  induction order with
  | nil => intro bs h; simp_all
  | cons i rest ih =>
    intro bs h
    cases x : get i with
    | none => simp [List.mapM_cons,x] at h
    | some v =>
      cases y : rest.mapM get with
      | none => simp [List.mapM_cons,x,y] at h
      | some vs =>
        have eq : v::vs = bs := by simpa [List.mapM_cons,x,y] using h
        subst bs
        cases vis : visible v <;> simp [x,Option.filter,vis] <;> exact ih vs y

theorem interrupted_visible (s : State) (b : Value) (hb : b ∈ interrupted s) :
    (stringVal (b.get "type") = "text" ∨ stringVal (b.get "type") = "reasoning") ∧
      (stringVal (b.get "text")).toList.all space = false := by
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hb
  obtain ⟨p,_,hp⟩ := Option.bind_eq_some_iff.mp hi
  unfold fragment at hp
  cases r : render i p with
  | none => simp [r] at hp
  | some v =>
    by_cases h : visible v = true <;> simp_all [Option.filter]
    simpa [visible,Pure.dasVisible] using h

/-- Relate streams that agree on the observable text and order but can carry
    different tool arguments, names, IDs, and closed tool-call payloads. -/
def publicClosed (c : Option Value) := c.map (fun b => (some b).filter visible)

def relatedSlot (p q : Slot) := p.tag = q.tag ∧ p.text = q.text ∧ publicClosed p.closed = publicClosed q.closed

inductive RelatedEdit : Edit → Edit → Prop where
  | same (e) : RelatedEdit e e
  | calls (i j : String) (n m : Option String) (a b : String) : RelatedEdit (.call i n a) (.call j m b)
  | closes (a b : Value) (ta : stringVal (a.get "type") = "tool-call") (tb : stringVal (b.get "type") = "tool-call") :
    RelatedEdit (.close a) (.close b)

inductive RelatedChunk : Chunk → Chunk → Prop where
  | part (i : String) {a b : Edit} (h : RelatedEdit a b) : RelatedChunk (.part i a) (.part i b)
  | usage (a b) : RelatedChunk (.usage a) (.usage b)
  | finish (r t a b) : RelatedChunk (.finish r a) (.finish t b)

private theorem related_edit {p q : Slot} {a b : Edit} (slots : relatedSlot p q) (edits : RelatedEdit a b) :
    relatedSlot (update (some p) a) (update (some q) b) := by
  obtain ⟨ht,hx,hc⟩ := slots
  cases l : p.closed <;> cases r : q.closed <;> simp_all [publicClosed]
  · cases edits with
    | same => cases a <;> simp [update,l,r,editOpen,relatedSlot,ht,hx,publicClosed]
    | calls => simp [update,l,r,editOpen,relatedSlot,ht,hx,publicClosed]
    | closes _ _ ta tb => simp [update,l,r,editOpen,relatedSlot,ht,hx,publicClosed,Option.filter,visible,Pure.dasVisible,ta,tb]
  · simp_all [update,relatedSlot,publicClosed]

private theorem related_fragment {p q : Slot} (h : relatedSlot p q) (i : String) :
    fragment i p = fragment i q := by
  obtain ⟨ht,hx,hc⟩ := h
  cases l : p.closed <;> cases r : q.closed <;> simp_all [publicClosed,fragment,render]
  unfold openBlock
  split <;> simp [Option.filter,visible,Pure.dasVisible,Value.get,stringVal]

private theorem update_related {a b : Edit} (h : RelatedEdit a b) {x y : Option Slot} (r : Option.Rel relatedSlot x y) :
    relatedSlot (update x a) (update y b) := by
  cases r with
  | some h' => exact related_edit h' h
  | none =>
    have eq : tag a = tag b := by cases h <;> simp_all [tag]
    exact related_edit (p := {tag := tag a}) (q := {tag := tag b}) ⟨eq,rfl,rfl⟩ h

private def relatedState (s t : State) := s.order = t.order ∧ ∀ i, Option.Rel relatedSlot (s.cells i) (t.cells i)

private theorem push_related {s t : State} (h : relatedState s t) {c d : Chunk} (rel : RelatedChunk c d) :
    relatedState (push s c) (push t d) := by
  obtain ⟨order,cells⟩ := h
  cases rel with
  | usage | finish => exact ⟨order,cells⟩
  | part k edits =>
    refine ⟨by simp [push,order],?_⟩
    intro i
    by_cases eq : i = k
    · subst i; simpa [push] using Option.Rel.some (update_related edits (cells k))
    · simpa [push,eq] using cells i

theorem interrupted_noninterference {xs ys : List Chunk} (inputs : List.Forall₂ RelatedChunk xs ys) :
    interrupted (consume xs) = interrupted (consume ys) := by
  have walk {s t : State} (hs : relatedState s t) : relatedState (consume xs s) (consume ys t) := by
    induction inputs generalizing s t with
    | nil => exact hs
    | cons h _ ih => exact ih (push_related hs h)
  obtain ⟨order,cells⟩ := walk (s := {}) (t := {}) ⟨rfl,fun _ => .none⟩
  unfold interrupted
  rw [order]
  apply List.filterMap_congr
  intro i _
  have visit {x y : Option Slot} (h : Option.Rel relatedSlot x y) :
      x.bind (fragment i) = y.bind (fragment i) := by
    cases h with
    | none => rfl
    | some h' => exact related_fragment h' i
  exact visit (cells i)

/-- The JS assembler returns an envelope without a block array unchanged, drops a
    mismatched array, and reconstructs the two-field object only when pruning. -/
def replayAfter (s : State) (bs : List Value) : Value :=
  match s.replay.get "blocks" with
  | .undef => s.replay
  | .arr ms =>
    if ms.length != bs.length then .undef
    else if (selected (kind s) bs).length = bs.length then s.replay
    else envelope (s.replay.get "response") ((paired (kind s) bs ms).map Prod.snd)
  | _ => .undef

def chunkJournal (s : State) (exit : Exit) :=
  (allBlocks s).bind fun bs =>
    (committedBody exit (kind s) (duplicate (selected (kind s) bs))
      (selected (kind s) bs) (interrupted s)).map (fun body => (body,replayAfter s bs))

theorem chunk_registration_iff (cs : List Chunk) (exit : Exit) (jsString : Value → String)
    (parse : String → Value) (src : Value) (old : Recorded) (id : Nat) (fresh : old id = none) (d : String) :
    let s := consume cs
    ((chunkJournal s exit).bind (fun (body,raw) => record old id (run jsString parse src body raw).digest id)) = some d ↔
      ∃ bs body, allBlocks s = some bs ∧
        committedBody exit (kind s) (duplicate (selected (kind s) bs)) (selected (kind s) bs) (interrupted s) = some body ∧
        ready jsString src body (replayAfter s bs) = true ∧
        strOpt (((replayAfter s bs).get "response").get "prefixDigest") = some d := by
  dsimp only
  cases eq : allBlocks (consume cs) with
  | none => simp [chunkJournal,eq]
  | some bs =>
    cases eb : committedBody exit (kind (consume cs)) (duplicate (selected (kind (consume cs)) bs)) (selected (kind (consume cs)) bs) (interrupted (consume cs)) with
    | none => simp [chunkJournal,eq,eb]
    | some body => simp [chunkJournal,eq,eb,fresh_registration _ _ _ _ _ _ _ fresh]

/-- For a producer finish, the digest recovered at the fresh object is exactly
    that of the messages handed to the SDK. Both bodies, the duplicate decision,
    and the last finish's replay are computed from the actual delivered chunks. -/
theorem producer_chunk_registration (cs : List Chunk) (exit : Exit) (hash : Hash) (lookup : Recorded)
    (api : String) (manual : Bool) (ctx : Value) (rows : List Row) (reply : Value)
    (requested : Option String) (done badArgs : Bool) (jsString : Value → String) (parse : String → Value)
    (src : Value) (old : Recorded) (id : Nat) (fresh : old id = none) (d : String) :
    let s := consume cs
    let req := bindPrefix hash lookup api manual ctx rows
    s.replay = (if carries done badArgs reply then envelope (DshWriterSource.header reply
      (requestedModel reply requested) req.digest) (marks reply) else .undef) →
    (((chunkJournal s exit).bind (fun (body,raw) => record old id (run jsString parse src body raw).digest id)) = some d ↔
      ∃ bs body, allBlocks s = some bs ∧
        committedBody exit (kind s) (duplicate (selected (kind s) bs)) (selected (kind s) bs) (interrupted s) = some body ∧
        ready jsString src body (replayAfter s bs) = true ∧ carries done badArgs reply = true ∧
        bs.length = (marks reply).length ∧ Pure.dpbBound api = true ∧ digestOfSent hash ctx req.sent = d) := by
  dsimp only
  intro lastReplay
  refine (chunk_registration_iff cs exit jsString parse src old id fresh d).trans ?_
  apply exists_congr
  intro bs
  apply exists_congr
  intro body
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  unfold replayAfter
  rw [lastReplay]
  cases hit : carries done badArgs reply with
  | false => simp [Value.get,strOpt]
  | true =>
    simp only [ite_true]
    change strOpt (((if (marks reply).length != bs.length then .undef
        else if _ then envelope _ _ else envelope _ _ : Value).get "response").get "prefixDigest") = some d ↔ _
    have read (h : Value) (ms : List Value) : (envelope h ms).get "response" = h := rfl
    by_cases size : bs.length = (marks reply).length
    · have count : ((marks reply).length != bs.length) = false := by simp [size]
      simp only [count,Bool.false_eq_true,ite_false]
      split <;> rw [read] <;> simp only [read,header_digest,sent_digest]
      all_goals cases b : Pure.dpbBound api <;> simp [size]
    · have ne := Ne.symm size
      simp [ne,size,Value.get,strOpt]

/-- Specialize to the adapter's delivered done finish. No independent assertion
    about what is in the assembler's replay register is required here. -/
theorem sdk_finish_registration (before : List Chunk) (reason : Value) (exit : Exit)
    (hash : Hash) (lookup : Recorded) (api : String) (manual : Bool) (ctx : Value) (rows : List Row)
    (reply : Value) (requested : Option String) (badArgs : Bool) (accepted : carries true badArgs reply = true)
    (jsString : Value → String) (parse : String → Value) (src : Value) (old : Recorded)
    (id : Nat) (fresh : old id = none) (d : String) :
    let req := bindPrefix hash lookup api manual ctx rows
    let raw := envelope (DshWriterSource.header reply (requestedModel reply requested) req.digest) (marks reply)
    let chunks := before ++ [.finish reason raw]
    let s := consume chunks
    ((chunkJournal s exit).bind (fun (body,metaValue) => record old id (run jsString parse src body metaValue).digest id)) = some d ↔
      ∃ bs body, allBlocks s = some bs ∧
        committedBody exit (kind s) (duplicate (selected (kind s) bs)) (selected (kind s) bs) (interrupted s) = some body ∧
        ready jsString src body (replayAfter s bs) = true ∧ bs.length = (marks reply).length ∧
        Pure.dpbBound api = true ∧ digestOfSent hash ctx req.sent = d := by
  dsimp only
  let req := bindPrefix hash lookup api manual ctx rows
  let raw := envelope (DshWriterSource.header reply (requestedModel reply requested) req.digest) (marks reply)
  let chunks := before ++ [Chunk.finish reason raw]
  have lastReplay : (consume chunks).replay = raw := by simp [chunks,consume,List.foldl_append,push]
  have proof := producer_chunk_registration chunks exit hash lookup api manual ctx rows reply requested true badArgs
    jsString parse src old id fresh d (by simpa [accepted] using lastReplay)
  simpa [accepted] using proof

end HarnessSecurity.DshBlockAssembly
