import PolicyPublication

namespace HarnessSecurity.PolicyHistory
open Pure PolicyPersistence PolicyCache PolicyPublication

abbrev ModeRecord := Record (Option String)

/-- One lifecycle, with one active projection unit. Tickets identify
    distinct snapshots across the await between capture and publication. -/
structure ProjectionState (σ : Type) where
  events : List E
  cell : Option (Cell σ)
  pending : Nat → Option (Record σ)
  slot : Slot (Record σ)

abbrev State := ProjectionState (Option String)

def emptyFor : ProjectionState σ := ⟨[], none, fun _ => none, ⟨none, none⟩⟩

def empty : State := ⟨[], none, fun _ => none, ⟨none, none⟩⟩

inductive Op
  | append (event : E)
  | live (ticket : Nat)
  | cold (ticket : Nat)
  | settle (ticket : Nat) (outcome : Option Outcome)

private def assign (pending : Nat → Option α) (ticket : Nat) (row : Option α) :=
  fun i => if i = ticket then row else pending i

/-- Capture uses the attached object's projection cell, or coldSnapshot's
    current memory slot. For a live capture, the row here is prospective:
    a flush/detachment failure settles without submitting it to storage. -/
def stepWith (fold : σ → E → σ) (init : σ) (v : Int) (sid : String) (h : Header) (s : ProjectionState σ) : Op → ProjectionState σ
  | .append event => {s with events := s.events ++ [event]}
  | .live k =>
    let result := read fold init s.cell (numbered 0 s.events)
    let row := (snapshot v result).map (fun r => ⟨sid, identity h, r⟩)
    let cell := match result with | .ok c | .gap c => some c
    {s with cell, pending := assign s.pending k row}
  | .cold k =>
    let row := refreshRow fold init v sid h s.slot.memory (numbered 0 s.events)
    {s with pending := assign s.pending k row}
  | .settle k outcome =>
    let slot := match s.pending k, outcome with
      | some r, some o => publish s.slot r o
      | _, _ => s.slot
    {s with slot, pending := assign s.pending k none}

abbrev step := stepWith mode none

/-- At the put boundary, the live capture is the exact payload selected by
    PolicyPersistence.write. putOK=true here observes the submitted payload
    before choosing the actual storage outcome in settle. -/
theorem live_submits_capture (v : Int) (sid : String) (h : Header) (s : State)
    (oid k : Nat) (owner : Option Nat) (flushOK jsonOK : Bool) (r : ModeRecord)
    (submit : (write sid oid owner h (snapshot v (read mode none s.cell (numbered 0 s.events)))
      flushOK jsonOK true).saved = some r) :
    (step v sid h s (.live k)).pending k = some r := by
  obtain ⟨row,slot,header,_⟩ := write_evidence _ _ _ _ _ _ _ _ _ submit
  simp [step,stepWith,assign,row,← slot,← header]

private def CellPrefix (fold : σ → E → σ) (init : σ) (xs : List E) (c : Option (Cell σ)) : Prop :=
  c = none ∨ ∃ pre tail, xs = pre ++ tail ∧ c = some ⟨pre.length, pre.foldl fold init⟩

private def Valid (fold : σ → E → σ) (init : σ) (v : Int) (sid : String) (h : Header) (s : ProjectionState σ) : Prop :=
  let backed := fun r => Backed fold init v sid h r s.events
  CellPrefix fold init s.events s.cell ∧ backed s.slot.memory ∧ backed s.slot.file ∧ ∀ k, backed (s.pending k)

private theorem cell_read (fold : σ → E → σ) (init : σ) (xs : List E) (c : Option (Cell σ)) (ok : CellPrefix fold init xs c) :
    read fold init c (numbered 0 xs) = .ok ⟨xs.length, xs.foldl fold init⟩ := by
  rcases ok with rfl | ⟨pre,tail,rfl,rfl⟩
  · exact cold_read ..
  · exact warm_read ..

private theorem preserved (fold : σ → E → σ) (init : σ) (v : Int) (sid : String) (h : Header) (s : ProjectionState σ) (op : Op)
    (ok : Valid fold init v sid h s) : Valid fold init v sid h (stepWith fold init v sid h s op) := by
  obtain ⟨cell, mem, file, pending⟩ := ok
  have absent : Backed fold init v sid h none s.events := Or.inl rfl
  cases op with
  | append e =>
    refine ⟨?_, backed_append _ _ _ _ _ _ _ _ mem, backed_append _ _ _ _ _ _ _ _ file,
      fun k => backed_append _ _ _ _ _ _ _ _ (pending k)⟩
    rcases cell with miss | ⟨pre,tail,eq,c⟩
    · exact Or.inl miss
    · exact Or.inr ⟨pre,tail++[e],by simp [stepWith,eq,List.append_assoc],c⟩
  | live k =>
    have readOK := cell_read fold init _ _ cell
    simp only [Valid,stepWith,readOK,snapshot,Option.map_some]
    refine ⟨Or.inr ⟨s.events,[],by simp,rfl⟩, mem, file, ?_⟩
    intro i
    by_cases eq : i = k
    · simp only [assign,eq,ite_true]
      exact Or.inr ⟨s.events,[],by simp,by simp [lookup,own_identity]⟩
    · simpa [assign,eq] using pending i
  | cold k =>
    refine ⟨cell,mem,file,?_⟩
    intro i
    by_cases eq : i = k
    · simpa [stepWith,assign,eq] using cold_refresh_supplies_prefix fold init v sid h
        s.slot.memory s.events [] mem
    · simpa [stepWith,assign,eq] using pending i
  | settle k result =>
    have slots :
        Backed fold init v sid h (stepWith fold init v sid h s (.settle k result)).slot.memory s.events ∧
        Backed fold init v sid h (stepWith fold init v sid h s (.settle k result)).slot.file s.events := by
      cases row : s.pending k with
      | none => simpa [stepWith,row] using And.intro mem file
      | some r =>
        have validRow := pending k
        rw [row] at validRow
        cases result with
        | none => simpa [stepWith,row] using And.intro mem file
        | some o => cases o <;> simp_all [stepWith,publish]
    refine ⟨cell,slots.1,slots.2,?_⟩
    intro i
    by_cases eq : i = k
    · simpa [stepWith,assign,eq] using absent
    · simpa [stepWith,assign,eq] using pending i

/-- The inputs are events and scheduling decisions. No checkpoint payload
    or premise about the state inside a checkpoint is supplied by the caller. -/
theorem projection_replay (fold : σ → E → σ) (init : σ) (v : Int) (sid : String) (h : Header) (ops : List Op) :
    let final := ops.foldl (stepWith fold init v sid h) emptyFor
    ∀ record ∈ [final.slot.memory, final.slot.file],
      prepared fold init v record sid h (numbered 0 final.events) =
        .ok (cursor final.events.length) (final.events.foldl fold init) := by
  have foldOK (s : ProjectionState σ) (ok : Valid fold init v sid h s) : Valid fold init v sid h (ops.foldl (stepWith fold init v sid h) s) := by
    induction ops generalizing s with
    | nil => exact ok
    | cons op rest ih => exact ih _ (preserved fold init _ _ _ _ _ ok)
  have absent : Backed fold init v sid h none [] := Or.inl rfl
  have valid := foldOK emptyFor ⟨Or.inl rfl, absent, absent, fun _ => absent⟩
  dsimp only
  intro record member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have backed : Backed fold init v sid h record (ops.foldl (stepWith fold init v sid h) emptyFor).events := by
    rcases member with rfl | rfl
    · exact valid.2.1
    · exact valid.2.2.1
  have restored := backed_restore _ _ _ _ _ _ _ backed
  unfold prepared
  cases hit : lookup record sid h <;> simp_all

theorem generated_replay (v : Int) (sid : String) (h : Header) (ops : List Op) :
    let final := ops.foldl (step v sid h) empty
    ∀ row ∈ [final.slot.memory,final.slot.file],
      prepared mode none v row sid h (numbered 0 final.events) =
        .ok (cursor final.events.length) (final.events.foldl mode none) :=
  projection_replay mode none v sid h ops

def setField (test : α → Bool) (field : α → String) (old : Option String) (e : α) :=
  if test e then some (field e) else old

theorem last_field_source (test : α → Bool) (field : α → String) (events : List α) (start : Option String) :
    (events.foldl (setField test field) start = start ∧ ∀ e ∈ events, test e = false) ∨
    ∃ pre e tail, events = pre ++ e :: tail ∧ test e = true ∧
      events.foldl (setField test field) start = some (field e) ∧ ∀ later ∈ tail, test later = false := by
  induction events generalizing start with
  | nil => exact Or.inl ⟨rfl,by simp⟩
  | cons x rest ih =>
    rcases ih (setField test field start x) with ⟨same,quiet⟩ | ⟨pre,e,tail,shape,isMode,value,last⟩
    · cases tag : test x with
      | false =>
        refine Or.inl ⟨by simpa [setField,tag] using same, ?_⟩
        simpa [tag] using quiet
      | true =>
        exact Or.inr ⟨[],x,rest,rfl,tag,by simpa [setField,tag] using same,quiet⟩
    · exact Or.inr ⟨x :: pre,e,tail,by rw [shape]; rfl,isMode,value,last⟩

/-- Every explicit recovered mode comes from the last mode-setting event of
    this object's log. The log alone does not identify the requesting actor. -/
theorem recovered_has_last_writer (v : Int) (sid : String) (h : Header) (ops : List Op)
    (row : Option ModeRecord) (n : Int) (m : String) :
    let final := ops.foldl (step v sid h) empty
    row ∈ [final.slot.memory, final.slot.file] →
    prepared mode none v row sid h (numbered 0 final.events) = .ok n (some m) →
    ∃ pre e tail, final.events = pre ++ e :: tail ∧ escalationModeEvent e.tag = true ∧
      e.mode = m ∧ ∀ later ∈ tail, escalationModeEvent later.tag = false := by
  dsimp only
  intro member observed
  rw [generated_replay v sid h ops row member] at observed
  have picked := (Cold.ok.inj observed).2
  change List.foldl (setField (fun e : E => escalationModeEvent e.tag) (fun e => e.mode)) none _ = some m at picked
  rcases last_field_source (fun e : E => escalationModeEvent e.tag) (fun e => e.mode) _ none with ⟨unchanged,_⟩ | ⟨pre,e,tail,shape,tag,value,last⟩
  · rw [unchanged] at picked
    contradiction
  · exact ⟨pre,e,tail,shape,tag,Option.some.inj (value.symm.trans picked),last⟩

def eventOf : Op → Option E
  | .append e => some e
  | _ => none

theorem projection_events (fold : σ → E → σ) (init : σ) (ops : List Op) (s : ProjectionState σ) (v : Int) (sid : String) (h : Header) :
    (ops.foldl (stepWith fold init v sid h) s).events = s.events ++ ops.filterMap eventOf := by
  induction ops generalizing s with
  | nil => simp
  | cons op rest ih =>
    rw [List.foldl_cons,ih]
    cases op <;> simp [stepWith,List.filterMap_cons,eventOf,List.append_assoc]

theorem events_of_run (ops : List Op) (s : State) (v : Int) (sid : String) (h : Header) :
    (ops.foldl (step v sid h) s).events = s.events ++ ops.filterMap eventOf :=
  projection_events mode none ops s v sid h

/-- Route the edit at the selected command position to this live object. If
    no later event sets a mode, either cache read retains that exact authorized
    preset, including when other writes settle later. -/
theorem command_survives_publication (env : WebPermissionCommand.Environment)
    (req : WebPermissionCommand.Request) (oid index : Nat) (v : Int) (h : Header)
    (m : String) (before after : List Op)
    (edit : (WebPermissionCommand.trace env req).edits[index]? = some (oid,.sandbox m))
    (quiet : ∀ e ∈ after.filterMap eventOf, escalationModeEvent e.tag = false) :
    let routed := (commandModeAt oid env req index).toList.map Op.append
    let final := (before ++ routed ++ after).foldl (step v req.sid h) empty
    (∀ row ∈ [final.slot.memory,final.slot.file],
      prepared mode none v row req.sid h (numbered 0 final.events) =
        .ok (cursor final.events.length) (some m)) ∧
    (env.owner = true ∨ (env.available = true ∧ ∃ i,
      Remote.permittedAt (env.policy req) WebPermissionCommand.endpoint i (Remote.session req.sid))) ∧
    (∃ live name bundle, env.lookup req.sid = some live ∧ oid = live.objectId ∧
      (WebPermissionCommand.trace env req).start = some (oid,name) ∧
      Presets.resolve env.presets env.auto (JsText.trim name) = some bundle ∧ bundle.sandbox = m) := by
  have hit : commandModeAt oid env req index = some (modeRecord m) := by simp [commandModeAt,edit]
  simp only [hit,Option.toList_some,List.map_cons,List.map_nil]
  obtain ⟨standing,live,name,bundle,lookup,object,start,authority,resolved,value⟩ :=
    command_standing env req oid m (List.mem_of_getElem? edit) (before.filterMap eventOf)
      (modeRecord m :: after.filterMap eventOf) _ _ rfl quiet
  refine ⟨?_,authority,⟨live,name,bundle,lookup,object,start,resolved,value⟩⟩
  intro row member
  rw [generated_replay _ _ _ _ row member]
  rw [selected_replay] at standing
  simp only [events_of_run, empty, List.nil_append, List.filterMap_append, List.filterMap_cons,
    eventOf, List.append_assoc, List.cons_append]
  simpa using standing

end HarnessSecurity.PolicyHistory
