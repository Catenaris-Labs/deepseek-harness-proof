import ApprovedEdit
import «ApprovalDisplayProgram.types»

namespace HarnessSecurity.ApprovalDisplay
open Lean

/-- JSON.parse at the browser boundary. The proofs inspect a decoded field,
    so they do not assume Lean and JavaScript agree on every JSON number. -/
abbrev Decode := String → Option Json

structure Root where
  toolNode : Bool
  hasRoot : Bool
  hasKind : Bool
  phase : String
  callId : String
  name : String
  raw : String
  deriving Repr, DecidableEq

def candidate (id : String) (r : Root) :=
  Pure.avMatch (r.toolNode && r.hasRoot) (r.callId == id) r.hasKind r.phase

def property (decode : Decode) (raw key : String) : Option Json := do
  let value ← decode raw
  (value.getObjVal? key).toOption

def command (decode : Decode) (r : Root) : Option String :=
  match property decode r.raw (Pure.avField r.name) with
  | some (.str text) => if text.isEmpty then none else some text
  | _ => none

def detail (decode : Decode) (callId : Option String) (roots : List Root) :=
  callId.bind fun id => (roots.find? (candidate id)).bind (command decode)

def First (p : α → Bool) (xs : List α) (x : α) : Prop :=
  p x = true ∧ ∃ pre post, xs = pre ++ x :: post ∧ ∀ y ∈ pre, (!p y) = true

private theorem first_iff (p : α → Bool) (xs : List α) (x : α) :
    xs.find? p = some x ↔ First p xs x := List.find?_eq_some_iff_append

theorem detail_origin (decode : Decode) (id : Option String) (xs : List Root) (text : String) :
    detail decode id xs = some text ↔ ∃ k r, id = some k ∧ First (candidate k) xs r ∧
      property decode r.raw (if r.name = "terminal_send" then "text" else "command") = some (.str text) ∧
      text ≠ "" := by
  cases id with
  | none => simp [detail]
  | some k =>
    change (xs.find? (candidate k)).bind (command decode) = some text ↔ _
    simp only [Option.bind_eq_some_iff,Option.some.injEq,first_iff]
    constructor
    · rintro ⟨r,hr,h⟩
      refine ⟨k,r,rfl,hr,?_⟩
      unfold command at h
      cases hp : property decode r.raw (Pure.avField r.name) with
      | none => simp [hp] at h
      | some v =>
        cases v <;> simp [hp] at h
        rename_i val
        obtain ⟨nz,rfl⟩ := h
        exact ⟨hp,nz⟩
    · rintro ⟨_,r,rfl,hr,hp,nz⟩
      exact ⟨r,hr,by simp [command,Pure.avField,hp,String.isEmpty_iff,nz]⟩

/-- Nothing following the selected root can fill in a missing command. -/
theorem matching_edit_detail (decode : Decode) (id : String) (xs : List Root) (r : Root)
    (first : First (candidate id) xs r) (edit : r.name = "edit")
    (ordinary : property decode r.raw "command" = none) :
    detail decode (some id) xs = none := by
  simp [detail,(first_iff ..).mpr first,command,Pure.avField,edit,ordinary]

/-- The file-mutation row passes its diff and output to ToolRow and omits bodyRaw.
    The focus callback closes over the originating row's public call ID. -/
def rowFocus (id state : String) (expanded enabled hasOutput hasDiff : Bool) : Option String :=
  if Pure.avOpen expanded (Pure.avCanExpand state false hasOutput hasDiff) && enabled
  then some id else none

theorem running_edit_focus (id : String) (expanded enabled : Bool) :
    rowFocus id "running" expanded enabled false true =
      (if expanded && enabled then some id else none) := by
  cases expanded <;> cases enabled <;> rfl

theorem preparing_row_focus (id : String) (expanded enabled hasOutput hasDiff : Bool) :
    rowFocus id "preparing" expanded enabled hasOutput hasDiff = none := by
  simp [rowFocus, Pure.avOpen, Pure.avCanExpand]

structure Cell where
  kind : String
  callId : Option String
  explicitKey : Option String
  sourceSeq : Option Nat
  index : Nat
  input : Option String
  deriving Repr, DecidableEq

def recordKey (c : Cell) :=
  c.explicitKey.getD (match c.callId,c.sourceSeq with
    | some id,_ => Pure.avCallKey c.kind id
    | none,some seq => Pure.avSeqKey c.kind (toString seq)
    | none,none => Pure.avIndexKey c.kind (toString c.index))

/-- The effect first focuses by public ID. A later render recovers its template
    by record key; Map construction makes the last streaming cell at an index
    the current cell. Lists use source turn/group/cell order. -/
def focus (id : String) (rows : List Cell) := (rows.find? (fun c => c.callId == some id)).map recordKey

def current (streaming : List Cell) (template : Cell) :=
  (streaming.reverse.find? (fun c => c.index == template.index)).getD template

def inspect (id : String) (onFocus render streaming : List Cell) : Option Cell :=
  (focus id onFocus).bind fun key => (render.find? (fun c => recordKey c == key)).map (current streaming)

theorem inspector_origin (id : String) (onFocus render streaming : List Cell) (seen : Cell) :
    inspect id onFocus render streaming = some seen ↔ ∃ f t,
      First (fun c => c.callId == some id) onFocus f ∧
      First (fun c => recordKey c == recordKey f) render t ∧
      ((∀ c ∈ streaming, c.index ≠ t.index) ∧ seen = t ∨
       First (fun c => c.index == t.index) streaming.reverse seen) := by
  simp only [inspect,focus,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨key,⟨f,hf,rfl⟩,t,ht,eq⟩
    refine ⟨f,t,(first_iff ..).mp hf,(first_iff ..).mp ht,?_⟩
    cases h : streaming.reverse.find? (fun c => c.index == t.index) with
    | none =>
      exact Or.inl ⟨by simpa using List.find?_eq_none.mp h,by simpa [current,h] using eq.symm⟩
    | some x =>
      have same : x = seen := by simpa [current,h] using eq
      exact Or.inr (same ▸ (first_iff ..).mp h)
  · rintro ⟨f,t,hf,ht,choice⟩
    refine ⟨_,⟨f,(first_iff ..).mpr hf,rfl⟩,t,(first_iff ..).mpr ht,?_⟩
    rcases choice with ⟨absent,eq⟩ | last
    · have h : streaming.reverse.find? (fun c => c.index == t.index) = none :=
        List.find?_eq_none.mpr (by simpa using absent)
      simp [current,h,eq]
    · simp [current,(first_iff ..).mpr last]

private theorem find_unique (test : α → Bool) (xs : List α) (v : α) (mem : v ∈ xs)
    (pass : test v = true) (unique : ∀ x ∈ xs, test x = true → x = v) :
    xs.find? test = some v := by
  cases h : xs.find? test with
  | none =>
    have absent := List.find?_eq_none.mp h v mem
    simp [pass] at absent
  | some x =>
    have eq := unique x (List.mem_of_find?_eq_some h) (List.find?_some h)
    simp [eq]

/-- A call survives reordering of unrelated records and repeated rendering
    without inspecting another row, provided its actual selection keys are
    unique at each lookup and that index has no divergent streaming value. -/
theorem stable_identity (id : String) (onFocus rows streaming : List Cell) (f t : Cell)
    (here : f ∈ onFocus) (call : f.callId = some id)
    (callUnique : ∀ c ∈ onFocus, c.callId = some id → c = f)
    (there : t ∈ rows) (key : recordKey t = recordKey f)
    (keyUnique : ∀ c ∈ rows, recordKey c = recordKey f → c = t)
    (overlay : ∀ c ∈ streaming, c.index = t.index → c = t) :
    inspect id onFocus rows streaming = some t := by
  have chosen := find_unique (fun (c : Cell) => c.callId == some id) onFocus f here (by simp [call])
    (by simpa using callUnique)
  have template := find_unique (fun c => recordKey c == recordKey f) rows t there (by simp [key])
    (by simpa using keyUnique)
  suffices current streaming t = t by simp [inspect,focus,chosen,template,this]
  cases h : streaming.reverse.find? (fun c => c.index == t.index) with
  | none => simp [current,h]
  | some c =>
    have eq := overlay c (List.mem_reverse.mp (List.mem_of_find?_eq_some h)) (by simpa using List.find?_some h)
    simp [current,h,eq]

/-- The first-party trajectory input renderer receives the entire decoded
    object. This observation reports the explicit boolean field, if present. -/
def explicitScope (decode : Decode) (row : Cell) : Option Bool := do
  let raw ← row.input
  let v ← property decode raw "replace_all"
  v.getBool?.toOption

theorem inspected_scope (id : String) (atFocus rows streaming : List Cell) (f t : Cell)
    (first : First (fun c => c.callId == some id) atFocus f)
    (selected : First (fun c => recordKey c == recordKey f) rows t)
    (stable : ∀ c ∈ streaming, c.index ≠ t.index) (decode : Decode) (raw : String)
    (input : t.input = some raw) (b : Bool) (field : property decode raw "replace_all" = some (.bool b)) :
    (inspect id atFocus rows streaming).bind (explicitScope decode) = some b := by
  have hit := (inspector_origin id atFocus rows streaming t).mpr ⟨f,t,first,selected,Or.inl ⟨stable,rfl⟩⟩
  rw [hit]
  simp [explicitScope,input,field,Json.getBool?]
  rfl

inductive Decision | allow | reject | abort | delegate deriving DecidableEq, Repr

/-- Opaque object identity of the pending request captured by the composer.
    Each event is a method invocation which actually reached that object. -/
abbrev Action := Nat × Decision

def settle (owner : Nat) (state : Option Decision) (a : Action) :=
  if a.1 = owner then state.orElse (fun _ => some a.2) else state

theorem first_settlement (owner : Nat) (xs : List Action) (state : Option Decision) :
    xs.foldl (settle owner) state =
      state.orElse (fun _ => (xs.find? (fun a => a.1 == owner)).map Prod.snd) := by
  induction xs generalizing state with
  | nil => cases state <;> rfl
  | cons a xs ih =>
    cases state <;> by_cases h : a.1 = owner <;> simp [settle,h,ih]

theorem click_origin (owner : Nat) (xs : List Action) :
    xs.foldl (settle owner) none = some .allow ↔
      ∃ pre post, xs = pre ++ (owner,.allow) :: post ∧ ∀ a ∈ pre, a.1 ≠ owner := by
  rw [first_settlement]
  simp only [Option.orElse_none,Option.map_eq_some_iff,first_iff,First]
  constructor
  · rintro ⟨⟨k,a⟩,⟨same,pre,post,cut,prior⟩,rfl⟩
    have eq : k = owner := by simpa using same
    subst k
    exact ⟨pre,post,cut,by simpa using prior⟩
  · rintro ⟨pre,post,cut,prior⟩
    exact ⟨(owner,.allow),⟨by simp,pre,post,cut,by simpa using prior⟩,rfl⟩

/-- Optional field of a successfully schema-validated edit object. A missing
    field and an explicit false remain distinguishable at the inspector. -/
def argumentScope (decode : Decode) (raw : String) : Option (Option Bool) :=
  if (decode raw).any (fun v => v.getObj?.isOk) then
    match property decode raw "replace_all" with
    | none => some none
    | some (.bool b) => some (some b)
    | _ => none
  else none

private theorem field_of_explicit (decode : Decode) (raw : String) (b : Bool)
    (read : argumentScope decode raw = some (some b)) :
    property decode raw "replace_all" = some (.bool b) := by
  unfold argumentScope at read
  split at read
  · cases h : property decode raw "replace_all" with
    | none => simp [h] at read
    | some v => cases v <;> simp_all
  · contradiction

/-- End-to-end implication for an approved edit which actually published.
    If the file read for that publication has multiple literal matches, the
    selected inspector input shows true whenever the chosen row carries the
    batch JSON for this capture and its streaming overlay has not replaced it. -/
theorem multiple_matches_visible (xs : List (ApprovalLifetime.Action ApprovedEdit.Args))
    (claims : List ApprovedEdit.Claim) (dispatch : ApprovedEdit.Claim → Waterfall.Dispatch)
    (run : ApprovedEdit.Claim → ApprovedEdit.Run) (c : ApprovedEdit.Claim) (effect : FileMutation.Effect)
    (order : claims.Perm (ApprovalLifetime.history xs (fun _ => ⟨0,none⟩)))
    (published : (c,effect) ∈ ApprovedEdit.publications claims dispatch run)
    (atFocus rows streaming : List Cell) (f t : Cell)
    (first : First (fun x => x.callId == some c.2.capture.callId) atFocus f)
    (selected : First (fun x => recordKey x == recordKey f) rows t)
    (stable : ∀ x ∈ streaming, x.index ≠ t.index)
    (decode : Decode) (raw : String) (input : t.input = some raw)
    (parsed : argumentScope decode raw = some c.2.capture.args.all) :
    c.2 ∈ ApprovalLifetime.installations c.1 xs ⟨0,none⟩ ∧
    ∃ path file after op, (run c).view.read path = some file ∧
      effect = .put op path (FileMutation.restore file.crlf after) ∧
      (1 < (file.text.splitOn (FileMutation.normalize c.2.capture.args.oldText)).length - 1 →
        (inspect c.2.capture.callId atFocus rows streaming).bind (explicitScope decode) = some true) := by
  obtain ⟨installed,_,_,_,actual,file,after,op,_,_,_,rd,edited,put,_⟩ :=
    ApprovedEdit.publication_origin xs claims dispatch run c effect order published
  refine ⟨installed,actual.key,file,after,op,rd,put,?_⟩
  intro many
  have options := ((FileMutation.edited_iff ..).mp edited).2.2.1
  change c.2.capture.args.all.getD false = true ∨
    (file.text.splitOn (FileMutation.normalize c.2.capture.args.oldText)).length - 1 = 1 at options
  have yes : c.2.capture.args.all = some true := by
    rcases options with b | one
    · cases v : c.2.capture.args.all <;> simp_all
    · omega
  exact inspected_scope _ _ _ _ _ _ first selected stable decode raw input true
    (field_of_explicit _ _ _ (yes ▸ parsed))

end HarnessSecurity.ApprovalDisplay
