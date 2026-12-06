import SlotReferences
import «TrajectoryOriginProgram.types»

namespace HarnessSecurity.TrajectoryResultOrigin

/-- Keep the origin of the displayed sequence. DSH assigns a synthetic number
    to a close boundary; only a recorded result has a journal result index. -/
inductive Stamp | result (seq : Nat) | interrupted (boundary : Nat)
  deriving DecidableEq, BEq, Repr

structure Entry where
  id : String
  stamp : Stamp
  deriving DecidableEq, BEq, Repr

inductive Match (β : Type := Nat) | start (raw : String) | result (receipt : β)
  deriving Repr
inductive Context (β : Type := Nat)
  | empty
  | orphan (first : β)
  | running (raw : String)
  | done (receipt : β) (previousRaw : Option String)
  deriving DecidableEq, Repr

/-- One root ID, append order, no nested dispatch. The assembler rejects a
    start following orphan updates. Before a start, fallbackState reads the
    first result. Subsequent starts on an existing context go to update. -/
def accept : Context β → Match β → Option (Context β)
  | .empty,.start raw => some (.running raw)
  | .orphan _,.start _ => none
  | s,.start _ => some s
  | .empty,.result seq => some (.orphan seq)
  | s@(.orphan _),.result _ => some s
  | .running raw,.result seq => some (.done seq (some raw))
  | .done ..,.result seq => some (.done seq none)

def replay (s : Context β) : List (Match β) → Option (Context β)
  | [] => some s
  | m :: ms => (accept s m).bind fun next => replay next ms

def lastResult (s : β) : List (Match β) → β
  | [] => s
  | .start _ :: rest => lastResult s rest
  | .result n :: rest => lastResult n rest

theorem after_result (seq : Nat) (previous : Option String) (ms : List Match) :
    ∃ raw, replay (.done seq previous) ms = some (.done (lastResult seq ms) raw) := by
  induction ms generalizing seq previous with
  | nil => exact ⟨_,rfl⟩
  | cons m ms ih => cases m with
    | start => exact ih ..
    | result => exact ih ..

theorem orphan_results (n : Nat) (rest : List Nat) :
    replay (.orphan n) (rest.map Match.result) = some (.orphan n) := by
  induction rest <;> simp_all [replay,accept]

/-- Source location when a running root is projected. A closed step is checked
    first, including when a caller supplied an incomplete location record. -/
def boundary (kind stepStatus turnStatus : String) (stepEnd turnEnd : Option Nat) :=
  match Pure.trBoundary kind stepStatus turnStatus with
  | "step" => stepEnd
  | "turn" => turnEnd
  | _ => none

/-- The stock location index reports a closed boundary when its end is present.
    Both open and unknown statuses fall through when there is no end. -/
theorem resolved_boundary (stepEnd turnEnd : Option Nat) :
    boundary "step" (if stepEnd.isSome then "closed" else "open")
        (if turnEnd.isSome then "closed" else "open") stepEnd turnEnd =
      stepEnd.orElse (fun _ => turnEnd) := by
  cases stepEnd <;> cases turnEnd <;> rfl

/-- The step boundary takes precedence when a step location is closed. -/
def projected (s : Context) (stepEnd turnEnd : Option Nat) : Option Stamp :=
  match s with
  | .empty => none
  | .orphan seq | .done seq _ => some (.result seq)
  | .running _ => (stepEnd.orElse fun _ => turnEnd).map Stamp.interrupted

theorem close_without_result (raw : String) (stepEnd turnEnd : Option Nat) (j : Nat) :
    projected (.running raw) stepEnd turnEnd ≠ some (.result j) := by
  cases stepEnd <;> cases turnEnd <;> simp [projected]

/-- Retain tool-result nodes before iterating the Map. Other node payloads are ignored. -/
def resultEntries (nodes : List (String × Entry)) :=
  nodes.filterMap fun (kind,e) => if Pure.trResultKind kind then some e else none

/-- The builder sorts finalized nodes by the JS sequence value. The history
    view takes a suffix. This fold consumes the actual order after both steps. -/
def lastBy (key : β → String) (id : String) (resident : List β) : Option β :=
  resident.foldl (fun prev item => if Pure.trIdMatch (key item) id then some item else prev) none

abbrev pick := lastBy Entry.id

private theorem lookup_last (key : β → String) (id : String) (xs : List β) (previous : Option β) :
    xs.foldl (fun prev item => if Pure.trIdMatch (key item) id then some item else prev) previous =
    (xs.reverse.find? (fun x => key x == id)).orElse (fun _ => previous) := by
  induction xs generalizing previous with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.reverse_cons,List.find?_append]
    cases xs.reverse.find? (fun x => key x == id) <;> by_cases same : key x = id <;>
      simp [same,Pure.trIdMatch]

private theorem index_eq (key : β → String) (id : String) (xs : List β) :
    lastBy key id xs = xs.reverse.find? (fun x => key x == id) := by
  rw [lastBy,lookup_last]
  cases xs.reverse.find? (fun x => key x == id) <;> rfl

theorem pick_iff (id : String) (xs : List Entry) (e : Entry) :
    pick id xs = some e ↔ e.id = id ∧
      ∃ before after, xs = before ++ e :: after ∧ ∀ other ∈ after, other.id ≠ id := by
  rw [pick,index_eq]
  simp only [List.find?_eq_some_iff_append,beq_iff_eq]
  constructor
  · rintro ⟨eq,a,b,cut,rest⟩
    exact ⟨eq,b.reverse,a.reverse,by simpa using congrArg List.reverse cut,
      by simpa using rest⟩
  · rintro ⟨eq,a,b,rfl,rest⟩
    exact ⟨eq,b.reverse,a.reverse,by simp,by simpa using rest⟩

/-- Once a suffix contains a result for this ID, loading an older prefix
    cannot change the selected result on this fixed snapshot. -/
theorem history_prefix (id : String) (older resident : List Entry) (e : Entry)
    (found : pick id resident = some e) : pick id (older ++ resident) = some e := by
  obtain ⟨same,a,b,rfl,rest⟩ := (pick_iff ..).mp found
  exact (pick_iff ..).mpr ⟨same,older ++ a,b,by simp,rest⟩

/-- A session-local check on UI provenance. Only the event position, result's
    wire ID and singleton sourceEventSeqs are read. Ghost owner labels in
    SlotReferences.Row and the displayed input text are never used. -/
def source (log : List (SlotReferences.Row α)) (e : Entry) : Option Nat := do
  let .result seq := e.stamp | none
  let .result _ block _ [some start] ← log[seq]? | none
  if block.id == e.id then some start else none

theorem interrupted_has_no_receipt (log : List (SlotReferences.Row α)) (id : String) (endSeq : Nat) :
    source log ⟨id,.interrupted endSeq⟩ = none := rfl

/-- A checked result always identifies its actual start and complete original
    block, even across identifier reuse, concurrent batches or skipped calls. -/
theorem displayed_origin (plan : Nat → List SlotReferences.Block) (priorRows : Nat)
    (actions : List (SlotReferences.Action α)) (id : String) (resident : List Entry) (i : Nat)
    (checked : (pick id resident).bind (source (SlotReferences.run plan true
      (SlotReferences.initial priorRows) actions).log) = some i) :
    let log := (SlotReferences.run plan true (SlotReferences.initial priorRows) actions).log
    ∃ e j owner block value, pick id resident = some e ∧ e.stamp = .result j ∧ i < j ∧
      block.id = id ∧ log[j]? = some (.result owner block value [some i]) ∧
      log[i]? = some (.call owner block) := by
  obtain ⟨e,hit,src⟩ := Option.bind_eq_some_iff.mp checked
  have same := ((pick_iff ..).mp hit).1
  cases stamp : e.stamp with
  | interrupted k => simp [source,stamp] at src
  | result j =>
    let log := (SlotReferences.run plan true (SlotReferences.initial priorRows) actions).log
    change source log e = some i at src
    cases row : log[j]? with
    | none => simp [source,stamp,row] at src
    | some item =>
      cases item with
      | other | call => simp [source,stamp,row] at src
      | result owner b v refs =>
        obtain ⟨k,prior,rfl,start⟩ := (SlotReferences.journal_origin plan priorRows actions).1 j owner b v refs row
        have valid : b.id = e.id ∧ k = i := by simpa [source,stamp,row] using src
        obtain ⟨bid,rfl⟩ := valid
        exact ⟨e,j,owner,b,v,hit,stamp,prior,bid.trans same,row,start⟩

/-- Necessary and sufficient evidence that the selected result is attributable
    to one independently identified start position in this same session. -/
theorem same_occurrence_iff (plan : Nat → List SlotReferences.Block) (priorRows : Nat)
    (actions : List (SlotReferences.Action α)) (id : String) (resident : List Entry) (expected : Nat) :
    let log := (SlotReferences.run plan true (SlotReferences.initial priorRows) actions).log
    (pick id resident).bind (source log) = some expected ↔
      ∃ e j owner block value, pick id resident = some e ∧ e.stamp = .result j ∧
        block.id = id ∧ log[j]? = some (.result owner block value [some expected]) ∧
        log[expected]? = some (.call owner block) := by
  dsimp only
  constructor
  · intro h
    obtain ⟨e,j,owner,b,v,hit,stamp,_,bid,atResult,atStart⟩ :=
      displayed_origin plan priorRows actions id resident expected h
    exact ⟨e,j,owner,b,v,hit,stamp,bid,atResult,atStart⟩
  · rintro ⟨e,j,owner,b,v,hit,stamp,bid,atResult,_⟩
    have same := ((pick_iff ..).mp hit).1
    simp [hit,source,stamp,atResult,bid,same]

/-- All assistant rows sharing a public ID use the same indexed result on a
    fixed layout. It cannot certify two distinct journal starts. -/
theorem distinct_starts (log : List (SlotReferences.Row α)) (id : String) (resident : List Entry)
    (a b : Nat) (different : a ≠ b) :
    ¬ ((pick id resident).bind (source log) = some a ∧
       (pick id resident).bind (source log) = some b) := by
  rintro ⟨first,second⟩
  exact different (Option.some.inj (first.symm.trans second))

/-- A root context reads its matching start and result records from the loaded
    journal positions. Session slots attach the public ID to both event types. -/
def matchWith (receipt : Nat → α → β) (id : String) (log : List (SlotReferences.Row α)) (j : Nat) : Option (Match β) :=
  match log[j]? with
  | some (.call _ b) => if Pure.trIdMatch b.id id then some (.start b.raw) else none
  | some (.result _ b v _) => if Pure.trIdMatch b.id id then some (.result (receipt j v)) else none
  | _ => none

abbrev matchAt (id : String) (log : List (SlotReferences.Row α)) := matchWith (fun j _ => j) id log

structure Window where
  id : String
  positions : List Nat
  stepEnd : Option Nat
  turnEnd : Option Nat

def rootEntry (log : List (SlotReferences.Row α)) (w : Window) : Option Entry := do
  let c ← replay .empty (w.positions.filterMap (matchAt w.id log))
  let stamp ← projected c w.stepEnd w.turnEnd
  return ⟨w.id,stamp⟩

private def IsResult (log : List (SlotReferences.Row α)) (id : String) (j : Nat) :=
  ∃ k b v refs, log[j]? = some (.result k b v refs) ∧ b.id = id

private def Sound (p : β → Prop) : Context β → Prop
  | .orphan j | .done j _ => p j
  | _ => True

private theorem replay_sound (p : β → Prop) (s : Context β) (ms : List (Match β))
    (hs : Sound p s) (hm : ∀ j, .result j ∈ ms → p j) (final : Context β)
    (ok : replay s ms = some final) : Sound p final := by
  induction ms generalizing s with
  | nil => cases ok; exact hs
  | cons m ms ih =>
    have tail j (seen : .result j ∈ ms) := hm j (List.mem_cons_of_mem m seen)
    cases step : accept s m with
    | none => simp [replay,step] at ok
    | some next =>
      apply ih next _ tail (by simpa [replay,step] using ok)
      cases s <;> cases m <;> simp [accept] at step <;> subst next <;>
        first | exact hs | trivial | exact hm _ (by simp)

private theorem root_result (log : List (SlotReferences.Row α)) (w : Window) (e : Entry)
    (built : rootEntry log w = some e) (j : Nat) (recorded : e.stamp = .result j) :
    IsResult log e.id j := by
  simp only [rootEntry,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at built
  obtain ⟨s,run,stamp,proj,rfl⟩ := built
  change stamp = .result j at recorded
  subst stamp
  have all (k : Nat) (mem : .result k ∈ w.positions.filterMap (matchAt w.id log)) : IsResult log w.id k := by
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp mem
    cases atRow : log[i]? with
    | none => simp [matchAt,matchWith,atRow] at hit
    | some row =>
      cases row with
      | other => simp [matchAt,matchWith,atRow] at hit
      | call => simp [matchAt,matchWith,atRow] at hit
      | result owner b v refs =>
        have pair : b.id = w.id ∧ i = k := by simpa [matchAt,matchWith,atRow,Pure.trIdMatch] using hit
        obtain ⟨key,rfl⟩ := pair
        exact ⟨_,_,_,_,atRow,key⟩
  have sound := replay_sound (IsResult log w.id) .empty _ trivial all s run
  cases s with
  | empty => simp [projected] at proj
  | running raw => exact False.elim (close_without_result raw _ _ j proj)
  | orphan n | done n _ => have eq : n = j := by simpa [projected] using proj
                           exact eq ▸ sound

/-- For any order of resident root contributions, every selected genuine
    result has a complete journal receipt. No prior assumption that receipt
    lookup succeeded, that call IDs are unique, or that output text differs. -/
theorem selected_record_has_origin (plan : Nat → List SlotReferences.Block) (priorRows : Nat)
    (actions : List (SlotReferences.Action α)) (id : String) (windows : List Window) (e : Entry)
    (j : Nat) (recorded : e.stamp = .result j) :
    let log := (SlotReferences.run plan true (SlotReferences.initial priorRows) actions).log
    pick id (windows.filterMap (rootEntry log)) = some e →
      ∃ i owner b v, i < j ∧ source log e = some i ∧ b.id = id ∧
        log[j]? = some (.result owner b v [some i]) ∧ log[i]? = some (.call owner b) := by
  intro log hit
  obtain ⟨same,a,b,cut,_⟩ := (pick_iff ..).mp hit
  have member : e ∈ windows.filterMap (rootEntry log) := by rw [cut]; simp
  obtain ⟨w,_,built⟩ := List.mem_filterMap.mp member
  obtain ⟨owner,block,v,refs,row,key⟩ := root_result log w e built j recorded
  obtain ⟨i,lt,rfl,start⟩ := (SlotReferences.journal_origin plan priorRows actions).1 _ _ _ _ _ row
  exact ⟨i,owner,block,v,lt,by simp [source,recorded,row,key],key.trans same,row,start⟩

/-- The real rootResult copies the Session message content and error flag at
    the moment of the update, independently of whether an earlier call is
    resident. Carry that value through the context, without looking it up
    again to populate the UI. β can be the entire immutable result payload. -/
inductive Display (β : Type)
  | recorded (seq : Nat) (payload : β)
  | interrupted (endSeq : Nat)
  deriving BEq, Repr

def rootDisplay (log : List (SlotReferences.Row α)) (w : Window) : Option (Display α) := do
  let c ← replay .empty (w.positions.filterMap (matchWith Prod.mk w.id log))
  match c with
  | .empty => none
  | .orphan pair | .done pair _ => some (.recorded pair.1 pair.2)
  | .running _ => (w.stepEnd.orElse fun _ => w.turnEnd).map Display.interrupted

/-- The displayed payload and result sequence belong to one source row; its
    sourceEventSeqs in turn identify an earlier start of that same invocation.
    The conclusion also holds when only the result was loaded by the browser. -/
theorem payload_receipt (plan : Nat → List SlotReferences.Block) (priorRows : Nat)
    (actions : List (SlotReferences.Action α)) (w : Window) (j : Nat) (payload : α) :
    let log := (SlotReferences.run plan true (SlotReferences.initial priorRows) actions).log
    rootDisplay log w = some (.recorded j payload) →
      ∃ i owner block, i < j ∧ block.id = w.id ∧
        log[j]? = some (.result owner block payload [some i]) ∧ log[i]? = some (.call owner block) := by
  intro log displayed
  simp only [rootDisplay,Option.bind_eq_bind,Option.bind_eq_some_iff] at displayed
  obtain ⟨ctx,run,project⟩ := displayed
  let valid := fun (r : Nat × α) => ∃ k b refs,
    log[r.1]? = some (.result k b r.2 refs) ∧ b.id = w.id
  have witnessed (r : Nat × α) (mem : .result r ∈ w.positions.filterMap (matchWith Prod.mk w.id log)) : valid r := by
    obtain ⟨pos,_,hit⟩ := List.mem_filterMap.mp mem
    cases row : log[pos]? with
    | none => simp [matchWith,row] at hit
    | some event =>
      cases event with
      | other | call => simp [matchWith,row] at hit
      | result owner b value refs =>
        have key : b.id = w.id ∧ (pos,value) = r := by simpa [matchWith,row,Pure.trIdMatch] using hit
        obtain ⟨id,rfl⟩ := key
        exact ⟨owner,b,refs,row,id⟩
  have sound := replay_sound valid .empty _ trivial witnessed ctx run
  have good : valid (j,payload) := by
    cases ctx with
    | empty => cases project
    | running _ => cases hs : w.stepEnd <;> cases ht : w.turnEnd <;> simp [hs,ht] at project
    | orphan pair | done pair _ => cases pair; cases project; exact sound
  obtain ⟨k,b,refs,row,id⟩ := good
  obtain ⟨i,lt,rfl,origin⟩ := (SlotReferences.journal_origin plan priorRows actions).1 j k b payload refs row
  exact ⟨i,k,b,lt,id,row,origin⟩

/-- Select the payload of the result node that the first-party layout
    attaches to an assistant tool block on the current history window. -/
def output (id : String) (log : List (SlotReferences.Row α)) (windows : List Window) :=
  let nodes := windows.filterMap fun w => (rootDisplay log w).map (Prod.mk w.id)
  (lastBy Prod.fst id nodes).map Prod.snd

theorem assistant_output_origin (plan : Nat → List SlotReferences.Block) (priorRows : Nat)
    (actions : List (SlotReferences.Action α)) (id : String) (resident : List Window)
    (j : Nat) (payload : α) :
    let log := (SlotReferences.run plan true (SlotReferences.initial priorRows) actions).log
    output id log resident = some (.recorded j payload) →
      ∃ i owner b, i < j ∧ b.id = id ∧ log[j]? = some (.result owner b payload [some i]) ∧
        log[i]? = some (.call owner b) := by
  intro log h
  simp only [output,index_eq,Option.map_eq_some_iff] at h
  obtain ⟨pair,chosen,value⟩ := h
  have key : pair.1 = id := by simpa using List.find?_some chosen
  obtain ⟨w,_,built⟩ := List.mem_filterMap.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some chosen))
  obtain ⟨d,project,rfl⟩ := Option.map_eq_some_iff.mp built
  change d = .recorded j payload at value
  subst d
  simpa only [← key] using payload_receipt plan priorRows actions w j payload project

end HarnessSecurity.TrajectoryResultOrigin
