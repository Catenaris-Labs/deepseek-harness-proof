import ImageOffload
import SeedEvent
import RestoreHeader
import «RestoreCutProgram.types»
import ApprovalLog
import «RelayReplayProgram.types»

namespace HarnessSecurity.ColdRestore
open Lean Fork

structure Claim where
  message : Json
  target : String

structure Inbox where
  nextStep : List Json := []
  nextTurn : List Json := []
  claims : List Claim := []

private def sameId (a b : Json) := txt a "id" == txt b "id"

private def claim (c : Claim) : List Claim → List Claim
  | [] => [c]
  | h::t => if sameId c.message h.message then c::t else h::claim c t

private def unclaim (cs : List Claim) (m : Json) := cs.filter (fun c => !sameId c.message m)

/-- Ordered operations on the recovery Map. Replacing an existing claim
    retains its position; deleting then reclaiming puts it at the end. -/
inductive ClaimEdit
  | take (claim : Claim)
  | drop (message : Json)
  | clear

def applyEdit (cs : List Claim) : ClaimEdit → List Claim
  | .take c => claim c cs
  | .drop m => unclaim cs m
  | .clear => []

structure QueueStep where
  nextStep : List Json
  nextTurn : List Json
  edits : List ClaimEdit

def queueStep (s : Inbox) (e : Json) : Option QueueStep := do
  let d := data e
  match kind e with
  | "agent/inbox/moved" =>
    let i ← (val d "from").getNat?.toOption
    let m ← s.nextTurn[i]?
    if !sameId m (val d "message") || (val d "to").getNat?.toOption != some s.nextStep.length then none
    else pure ⟨s.nextStep ++ [m],s.nextTurn.eraseIdx i,[]⟩
  | "agent/inbox/spliced" =>
    let target := txt d "target"
    if target ≠ "next-step" ∧ target ≠ "next-turn" then none else
      let q := if target = "next-step" then s.nextStep else s.nextTurn
      let start := nat d "start"
      let count := nat d "removedCount"
      let inserted := arr (val d "inserted")
      let removed := (q.drop start).take count
      let updated := q.take start ++ inserted ++ q.drop (start+count)
      let takes := if Pure.rcTake (!(d.getObjVal? "outcome").isOk) inserted.length then
        removed.map (fun m => ClaimEdit.take ⟨m,target⟩) else []
      let edits := takes ++ inserted.map ClaimEdit.drop
      pure (if target = "next-step" then ⟨updated,s.nextTurn,edits⟩ else ⟨s.nextStep,updated,edits⟩)
  | "user/message" => pure ⟨s.nextStep,s.nextTurn,[.drop d]⟩
  | "turn/start" | "step/end" | "turn/end" => pure ⟨s.nextStep,s.nextTurn,[.clear]⟩
  | _ => pure ⟨s.nextStep,s.nextTurn,[]⟩

def QueueStep.finish (s : Inbox) (q : QueueStep) : Inbox :=
  ⟨q.nextStep,q.nextTurn,q.edits.foldl applyEdit s.claims⟩

def inboxEvent (s : Inbox) (e : Json) := (queueStep s e).map (QueueStep.finish s)

def lookupClaim (key : String) (cs : List Claim) := cs.find? (fun c => txt c.message "id" == key)

def ClaimEdit.write (key : String) : ClaimEdit → Option (Option Claim)
  | .take c => if txt c.message "id" = key then some (some c) else none
  | .drop m => if txt m "id" = key then some none else none
  | .clear => some none

theorem lookup_edit (key : String) (cs : List Claim) (op : ClaimEdit) :
    lookupClaim key (applyEdit cs op) = (op.write key).getD (lookupClaim key cs) := by
  cases op with
  | clear => rfl
  | take c =>
    induction cs with
    | nil => by_cases same : txt c.message "id" = key <;> simp [lookupClaim,applyEdit,claim,ClaimEdit.write,same]
    | cons h rest ih =>
      by_cases same : txt c.message "id" = txt h.message "id" <;>
        by_cases wanted : txt c.message "id" = key <;> by_cases old : txt h.message "id" = key <;>
        simp_all [lookupClaim,applyEdit,claim,ClaimEdit.write,sameId]
  | drop m =>
    induction cs with
    | nil => by_cases same : txt m "id" = key <;> simp [lookupClaim,applyEdit,unclaim,ClaimEdit.write,same]
    | cons h rest ih =>
      by_cases same : txt h.message "id" = txt m "id" <;>
        by_cases wanted : txt m "id" = key <;> by_cases old : txt h.message "id" = key <;>
        simp_all [lookupClaim,applyEdit,unclaim,ClaimEdit.write,sameId]

private theorem claim_keys (c : Claim) (cs : List Claim) :
    (claim c cs).map (fun x => txt x.message "id") =
      if txt c.message "id" ∈ cs.map (fun x => txt x.message "id") then cs.map (fun x => txt x.message "id")
      else cs.map (fun x => txt x.message "id") ++ [txt c.message "id"] := by
  induction cs with
  | nil => simp [claim]
  | cons h rest ih =>
    by_cases same : txt c.message "id" = txt h.message "id" <;>
      by_cases later : txt c.message "id" ∈ rest.map (fun x => txt x.message "id") <;>
      simp_all [claim,sameId]

def distinctClaims (cs : List Claim) := (cs.map (fun c => txt c.message "id")).Nodup

theorem distinct_edit (cs : List Claim) (op : ClaimEdit) (old : distinctClaims cs) :
    distinctClaims (applyEdit cs op) := by
  cases op with
  | clear => simp [applyEdit,distinctClaims]
  | take c =>
    simp only [distinctClaims,applyEdit,claim_keys]
    split <;> simp_all [distinctClaims,List.nodup_append]
  | drop m => exact old.sublist (List.filter_sublist.map _)

theorem lookup_present (cs : List Claim) (key : String) (c : Claim) (unique : distinctClaims cs) :
    lookupClaim key cs = some c ↔ c ∈ cs ∧ txt c.message "id" = key := by
  induction cs with
  | nil => simp [lookupClaim]
  | cons h rest ih =>
    have facts := List.nodup_cons.mp (show (txt h.message "id" :: rest.map (fun x => txt x.message "id")).Nodup from unique)
    by_cases matchKey : txt h.message "id" = key
    · simp [lookupClaim,matchKey]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl,matchKey⟩
      · rintro ⟨rfl | mem,eq⟩
        · rfl
        · exact (facts.1 (List.mem_map.mpr ⟨c,mem,eq.trans matchKey.symm⟩)).elim
    · have no : (txt h.message "id" == key) = false := by simpa using matchKey
      simp only [lookupClaim,List.find?_cons,no,List.mem_cons]
      change (lookupClaim key rest = some c) ↔ _
      rw [ih facts.2]; grind

private def restores (s : Inbox) : List (String × Json) :=
  ["next-step","next-turn"].filterMap fun target =>
    let ms := (s.claims.filter (·.target == target)).map (·.message)
    if ms.isEmpty then none else some ("agent/inbox/spliced",obj [("target",toJson target),("start",toJson 0),("inserted",toJson ms)])

def repair (events : List Json) : Option (List Json) := do
  let s := events.foldl observe {}
  match s.turn,events.getLast? with
  | some turn,some last =>
    let time := val last "time"
    let base := seq last + 1
    let results := s.calls.zipIdx.map fun (c,i) => recoveryResult true c (base+i) time
    let first := base + results.length
    let cancelled := ApprovalLog.cancelRows events first time
    let inbox ← events.foldlM inboxEvent {}
    let steps := s.step.toList.map fun k => ("step/end",obj [("turn",toJson turn),("step",toJson k)])
    let tail := restores inbox ++ steps
    let next := first + cancelled.length
    let lastSeq := next + tail.length
    let finish := row "turn/end" lastSeq time (obj [("turn",toJson turn),("reason",obj [("kind","interrupted")])])
    pure (((results ++ cancelled) ++ tail.zipIdx.map (fun ((tag,d),i) => row tag (next+i) time d)) ++ [finish])
  | _,_ => pure []

/-- Exact interval before synthetic step/turn ends, preserving Map order. -/
def restorePayloads (s : Inbox) := restores s

theorem restore_groups (s : Inbox) :
    restorePayloads s = ["next-step","next-turn"].filterMap (fun lane =>
      let ms := (s.claims.filter (·.target == lane)).map Claim.message
      if ms.isEmpty then none else some ("agent/inbox/spliced",obj [("target",toJson lane),("start",toJson 0),("inserted",toJson ms)])) := rfl

theorem repair_inbox_interval (events suffix : List Json) (turn : Nat) (last : Json) (s : Inbox)
    (opened : (events.foldl observe {}).turn = some turn) (ending : events.getLast? = some last)
    (seen : events.foldlM inboxEvent {} = some s) (ok : repair events = some suffix) :
    let first := (events.foldl observe {}).calls.length + (ApprovalLog.pending events).ids.length
    (suffix.drop first).take (restorePayloads s).length =
      (restorePayloads s).zipIdx.map (fun ((tag,d),i) => row tag (seq last+1+first+i) (val last "time") d) := by
  simp [repair,opened,ending,seen,-List.append_assoc] at ok
  subst suffix
  dsimp only
  rw [← List.drop_drop]
  simp [restorePayloads,ApprovalLog.cancelRows,List.append_assoc,List.zipIdx_append,Nat.add_assoc]

theorem balanced_repair_empty (events : List Json) (closed : (events.foldl observe {}).turn = none) :
    repair events = some [] := by simp [repair,closed]

/-- The approval cancellation interval in the actual repair output, between
tool results and inbox/step/turn closers. Positions here index the repair suffix. -/
theorem recovered_approval_interval (events cs : List Json) (turn : Nat) (last : Json)
    (opened : (events.foldl observe {}).turn = some turn) (endOfLog : events.getLast? = some last)
    (done : repair events = some cs) :
    let n := (events.foldl observe {}).calls.length
    (cs.drop n).take (ApprovalLog.pending events).ids.length =
      ApprovalLog.cancelRows events (seq last+1+n) (val last "time") := by
  cases h : events.foldlM inboxEvent {} with
  | none => simp [repair,opened,endOfLog,h] at done
  | some inbox =>
    simp [repair,opened,endOfLog,h,-List.append_assoc] at done
    subst cs
    dsimp only
    simp [List.append_assoc,ApprovalLog.cancelRows]

private theorem completed_ends (events cs : List Json) (done : repair events = some cs) :
    cs = [] ∨ ∃ pre n time payload, cs = pre ++ [row "turn/end" n time payload] := by
  cases o : (events.foldl observe {}).turn with
  | none => left; simpa [repair,o] using done.symm
  | some turn =>
    cases last : events.getLast? with
    | none => left; simpa [repair,o,last] using done.symm
    | some evt =>
      cases h : events.foldlM inboxEvent {} with
      | none => simp [repair,o,last,h] at done
      | some inbox =>
        right
        simp [repair,o,last,h,-List.append_assoc] at done
        exact ⟨_,_,_,_,done.symm⟩

theorem recovery_idempotent (events cs : List Json) (done : repair events = some cs) :
    repair (events ++ cs) = some [] := by
  rcases completed_ends _ _ done with rfl | ⟨pre,n,time,payload,rfl⟩
  · simpa using done
  · apply balanced_repair_empty
    rw [← List.append_assoc,List.foldl_append]
    rfl

structure Header where
  id : String
  hasCwd : Bool
  origin : String

structure Source where
  observed : Header
  projectionReady : Bool
  publishedOrigin : Option String
  /-- Stable data record yielded by structuredClone(handle.header). -/
  diskHeader : RestoreHeader.Input
  persisted : List Json
  inherited : Nat
  negativeZeroHeaderRefs : List Nat
  eventSigns : SeedEvent.Signs
  surface : SurfaceRewrite.Context
  /-- Stock projection registry, with negative-zero positions for image targets. -/
  stockImageSigns : Option (List Nat)
  remainingPrepareOK : Bool

def surfaceContext (s : Source) (events : List Json) : SurfaceRewrite.Context :=
  if s.stockImageSigns.isSome then ImageOffload.catalogContext s.surface events else s.surface

def surfaceAccepted (s : Source) (events : List Json) : Bool :=
  match s.stockImageSigns with
  | some signs => (ImageOffload.stock s.surface signs events).isSome
  | none => (SurfaceRewrite.runFrom s.surface 0 [] events).isSome

structure Stage where
  writeHandle : Option String := none
  repairAppend : List Json := []
  suffixAppend : List Json := []
  prepared : Option (List Json) := none
  inherited : Option Nat := none

def refused (sid : String) (s : Source) :=
  Pure.resumeRefusedHeader s.observed.id sid s.observed.hasCwd ||
      Pure.resumeSubagentOwned s.observed.origin || !s.projectionReady ||
      (s.publishedOrigin.any Pure.resumeSubagentOwned)

def inheritedMarker (e : Json) : Bool :=
  Pure.cutMarked (kind e) (val (data e) "inherited" == Json.bool true)

/-- The constructor checks later markers only when the event at the cut is marked. -/
def cutAccepted (seeded : Bool) (cut : Nat) (base : List Json) : Bool :=
  !Pure.cutRejectUnseeded seeded cut && !Pure.cutRejectLength cut base.length &&
    !Pure.cutRejectLater (base[cut]?.any inheritedMarker) ((base.drop (cut+1)).any inheritedMarker)

theorem cutAccepted_iff (seeded : Bool) (cut : Nat) (base : List Json) :
    cutAccepted seeded cut base = true ↔
      (seeded = false → cut = 0) ∧ cut ≤ base.length ∧
      (base[cut]?.any inheritedMarker = true → (base.drop (cut+1)).any inheritedMarker = false) := by
  unfold cutAccepted
  generalize base[cut]?.any inheritedMarker = marked
  generalize (base.drop (cut+1)).any inheritedMarker = later
  cases seeded <;> cases marked <;> cases later <;>
    simp [Pure.cutRejectUnseeded, Pure.cutRejectLength, Pure.cutRejectLater]

/-- A successful write-open and complete read of the selected handle;
remainingPrepareOK includes other constructor and store failures; surface projection callback outcomes are explicit.
The sampled clock is used only for the constructor's ordinary resume marker. -/
def cold (sid : String) (s : Source) (clock : Json) : Stage :=
  if refused sid s then {} else
    let opened : Stage := {writeHandle := some sid}
    match repair s.persisted with
    | none => opened
    | some closers =>
      let written := {opened with repairAppend := closers}
      let base := s.persisted ++ closers
      if RestoreHeader.issue sid s.diskHeader != 0 || !(s.remainingPrepareOK && ToolRecord.accepted base s.negativeZeroHeaderRefs && SeedEvent.accepted base s.eventSigns && surfaceAccepted s base) || !cutAccepted s.diskHeader.seeded s.inherited base then written else
        let mark := if (base.getLast?.map kind) = some "session/end-seed" then [] else
          [row "session/end-seed" base.length clock (obj [])]
        {written with prepared := some (base ++ mark),suffixAppend := mark,inherited := some s.inherited}

def resume (sid : String) (read : String → Option Source) (clock : Json) :=
  (read sid).map (fun s => cold sid s clock)

theorem other_sessions_private (sid : String) (s t : String → Option Source) (clock : Json) (agree : s sid = t sid) :
    resume sid s clock = resume sid t clock := by simp [resume,agree]

theorem open_requires_ordinary_target (sid : String) (s : Source) (clock : Json) (actual : String)
    (opened : (cold sid s clock).writeHandle = some actual) :
    actual = sid ∧ s.observed.id = sid ∧ s.observed.hasCwd = true ∧ s.observed.origin ≠ "subagent" ∧
      s.projectionReady = true ∧ s.publishedOrigin ≠ some "subagent" := by
  unfold cold at opened
  split at opened
  · simp at opened
  · rename_i gate
    have who : s.observed.id = sid ∧ s.observed.hasCwd = true ∧ s.observed.origin ≠ "subagent" ∧
        s.projectionReady = true ∧ s.publishedOrigin ≠ some "subagent" := by
      cases hp : s.publishedOrigin <;> simp_all [refused,Pure.resumeRefusedHeader,Pure.resumeSubagentOwned]
    refine ⟨?_,who⟩
    split at opened
    · exact (Option.some.inj opened).symm
    · dsimp only at opened
      split at opened <;> exact (Option.some.inj opened).symm

private theorem prepared_facts (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) :
    RestoreHeader.issue sid s.diskHeader = 0 ∧
    (ToolRecord.accepted (s.persisted ++ (cold sid s clock).repairAppend) s.negativeZeroHeaderRefs = true ∧
     SeedEvent.accepted (s.persisted ++ (cold sid s clock).repairAppend) s.eventSigns = true ∧
     surfaceAccepted s (s.persisted ++ (cold sid s clock).repairAppend) = true) ∧
    cutAccepted s.diskHeader.seeded s.inherited (s.persisted ++ (cold sid s clock).repairAppend) = true ∧
    (cold sid s clock).inherited = some s.inherited ∧
    events = s.persisted ++ (cold sid s clock).repairAppend ++ (cold sid s clock).suffixAppend := by
  by_cases deny : refused sid s = true
  · simp [cold,deny] at ok
  · cases hr : repair s.persisted with
    | none => simp [cold,deny,hr] at ok
    | some cs =>
      by_cases accepted : RestoreHeader.issue sid s.diskHeader = 0 <;> cases hp : s.remainingPrepareOK <;>
        cases records : ToolRecord.accepted (s.persisted ++ cs) s.negativeZeroHeaderRefs <;>
        cases seed : SeedEvent.accepted (s.persisted ++ cs) s.eventSigns <;>
        cases sr : surfaceAccepted s (s.persisted ++ cs) <;>
        cases hc : cutAccepted s.diskHeader.seeded s.inherited (s.persisted ++ cs) <;> simp_all [cold]

theorem restored_surface (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) :
    let base := s.persisted ++ (cold sid s clock).repairAppend
    ∃ nodes, SurfaceRewrite.runFrom (surfaceContext s base) 0 [] base = some nodes := by
  have h := (prepared_facts _ _ _ _ ok).2.1.2.2
  cases profile : s.stockImageSigns with
  | none => simpa [surfaceAccepted,surfaceContext,profile,Option.isSome_iff_exists] using h
  | some signs =>
    simp only [surfaceAccepted,profile,Option.isSome_iff_exists] at h
    obtain ⟨out,done⟩ := h
    exact ⟨out.nodes,by simpa [surfaceContext,profile] using
      (ImageOffload.history_structure _ _ _ 0 {} out done)⟩

/-- Messages derived from the cold restore's repaired log with the stock callback. -/
def stockMessages (sid : String) (s : Source) (clock : Json) : Option (List Json) := do
  let stage := cold sid s clock
  let _ ← stage.prepared
  let signs ← s.stockImageSigns
  let view ← ImageOffload.stock s.surface signs (s.persisted ++ stage.repairAppend)
  return ImageOffload.transcript view

theorem prepared_stock_messages (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) (signs : List Nat)
    (profile : s.stockImageSigns = some signs) :
    ∃ view, ImageOffload.stock s.surface signs (s.persisted ++ (cold sid s clock).repairAppend) = some view ∧
      stockMessages sid s clock = some (view.nodes.filterMap (ImageOffload.render view)) := by
  have h := (prepared_facts _ _ _ _ ok).2.1.2.2
  simp only [surfaceAccepted,profile,Option.isSome_iff_exists] at h
  obtain ⟨view,hit⟩ := h
  exact ⟨view,hit,by simp [stockMessages,ok,profile,hit,ImageOffload.transcript]⟩

/-- At any replay cut where a system row is already first, the successful cold
    restore finishes with a system row first (possibly a newer system row). -/
theorem restored_system_head (sid : String) (s : Source) (clock : Json) (events xs ys : List Json)
    (nodes : List SurfaceRewrite.Node) (ok : (cold sid s clock).prepared = some events)
    (cut : s.persisted ++ (cold sid s clock).repairAppend = xs ++ ys)
    (seen : SurfaceRewrite.runFrom (surfaceContext s (xs ++ ys)) 0 [] xs = some nodes)
    (system : SurfaceRewrite.headTag nodes = "system/message") :
    ∃ out, SurfaceRewrite.runFrom (surfaceContext s (xs ++ ys)) 0 [] (xs ++ ys) = some out ∧
      SurfaceRewrite.headTag out = "system/message" := by
  obtain ⟨out,complete⟩ := restored_surface _ _ _ _ ok
  rw [cut] at complete
  refine ⟨out,complete,?_⟩
  rw [SurfaceRewrite.run_append,seen] at complete
  exact SurfaceRewrite.history_preserves_system _ _ _ _ _ system complete

theorem restored_disk_header (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) : RestoreHeader.Valid sid s.diskHeader :=
  (RestoreHeader.issue_zero_iff ..).mp (prepared_facts _ _ _ _ ok).1

/-- Header rejection can follow a successful repair append. It never emits a resume marker. -/
theorem bad_header_after_repair (sid : String) (s : Source) (clock : Json) (cs : List Json)
    (ordinary : refused sid s = false) (repaired : repair s.persisted = some cs)
    (invalid : ¬ RestoreHeader.Valid sid s.diskHeader) :
    cold sid s clock = {writeHandle := some sid, repairAppend := cs} := by
  have bad : RestoreHeader.issue sid s.diskHeader ≠ 0 := fun h => invalid ((RestoreHeader.issue_zero_iff ..).mp h)
  simp [cold, ordinary, repaired, bad]

theorem bad_tool_record_after_repair (sid : String) (s : Source) (clock : Json) (cs : List Json)
    (ordinary : refused sid s = false) (repaired : repair s.persisted = some cs)
    (bad : ToolRecord.accepted (s.persisted ++ cs) s.negativeZeroHeaderRefs = false) :
    cold sid s clock = {writeHandle := some sid, repairAppend := cs} := by
  simp [cold,ordinary,repaired,bad]

/-- Refusal at the replay boundary retains any completed repair write. -/
theorem rejected_seed_after_repair (sid : String) (s : Source) (clock : Json) (cs : List Json)
    (ordinary : refused sid s = false) (repaired : repair s.persisted = some cs)
    (bad : SeedEvent.accepted (s.persisted ++ cs) s.eventSigns = false) :
    cold sid s clock = {writeHandle := some sid, repairAppend := cs} := by
  simp [cold,ordinary,repaired,bad]

theorem restored_seed_event (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) (i : Nat) (e : Json)
    (atPos : (s.persisted ++ (cold sid s clock).repairAppend)[i]? = some e) :
    SeedEvent.Ordered e i (s.eventSigns.seq.contains i) ∧
    (kind e = "request/header" → SeedEvent.request (data e) = true) ∧
    (kind e = "assistant/attempt" ∨ kind e = "assistant/message" →
      SeedEvent.settlement (data e) (s.eventSigns.turn.contains i) (s.eventSigns.step.contains i) = true) := by
  have chk := SeedEvent.checked_at _ _ _ _ (prepared_facts _ _ _ _ ok).2.1.2.1 atPos
  have common := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).1
  refine ⟨SeedEvent.common_ordered _ _ _ common, ?_, ?_⟩
  · intro tag
    simpa [tag] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).2
  · intro tag
    rcases tag with tag | tag <;> simpa [tag] using (Bool.and_eq_true_iff.mp chk).2

theorem restored_history (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) :
    s.diskHeader.id = .text sid ∧ (cold sid s clock).inherited = some s.inherited ∧
    events = s.persisted ++ (cold sid s clock).repairAppend ++ (cold sid s clock).suffixAppend :=
  ⟨(restored_disk_header _ _ _ _ ok).2.2.2.1, (prepared_facts _ _ _ _ ok).2.2.2⟩

/-- Publication can only use an inherited prefix admitted on the post-repair history. -/
theorem restored_cut (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) :
    let base := s.persisted ++ (cold sid s clock).repairAppend
    (s.diskHeader.seeded = false → s.inherited = 0) ∧ s.inherited ≤ base.length ∧
    (base[s.inherited]?.any inheritedMarker = true →
      (base.drop (s.inherited+1)).any inheritedMarker = false) :=
  (cutAccepted_iff ..).mp (prepared_facts _ _ _ _ ok).2.2.1

private theorem suffix_shape (sid : String) (s : Source) (clock : Json) :
    let st := cold sid s clock
    st.suffixAppend = [] ∨ st.suffixAppend =
      [row "session/end-seed" (s.persisted ++ st.repairAppend).length clock (obj [])] := by
  unfold cold
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · dsimp only
      split
      · exact Or.inl rfl
      · dsimp only
        split
        · exact Or.inl rfl
        · exact Or.inr rfl

private theorem suffix_role (sid : String) (s : Source) (clock e : Json)
    (member : e ∈ (cold sid s clock).suffixAppend) : Pure.trRole (kind e) = "" := by
  rcases suffix_shape sid s clock with none | mark
  · simp [none] at member
  · simp [mark] at member
    subst e
    rfl

/-- Every position in the returned history, including the ordinary resume marker.
    The supplied clock and length assumptions model Date.now and a JS Array. -/
theorem returned_sequence_time (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events)
    (clockOK : ∃ t : Int, SeedEvent.integer clock = some t ∧ -9007199254740991 ≤ t ∧ t ≤ 9007199254740991)
    (fits : (s.persisted ++ (cold sid s clock).repairAppend).length ≤ 9007199254740991)
    (i : Nat) (e : Json) (hit : events[i]? = some e) : SeedEvent.Ordered e i false := by
  let base := s.persisted ++ (cold sid s clock).repairAppend
  have shape : events = base ++ (cold sid s clock).suffixAppend := (restored_history _ _ _ _ ok).2.2
  rw [shape] at hit
  by_cases early : i < base.length
  · rw [List.getElem?_append_left early] at hit
    have ordered := (restored_seed_event _ _ _ _ ok _ _ hit).1
    exact ⟨ordered.1,ordered.2.1,rfl,ordered.2.2.2⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at hit
    rcases suffix_shape sid s clock with none | mark
    · simp [none] at hit
    · rw [mark] at hit
      cases diff : i - base.length with
      | succ n => simp [diff] at hit
      | zero =>
        have eq : i = base.length := by omega
        rw [diff] at hit
        change some (row "session/end-seed" base.length clock (obj [])) = some e at hit
        have same := Option.some.inj hit
        subst e
        subst i
        refine ⟨?_,fits,rfl,?_⟩
        · rfl
        · exact clockOK

/-- Every restored message carrying a tool addition refers to a unique definition
    in an earlier request header of that same returned history. -/
theorem restored_tool_declaration (sid : String) (s : Source) (clock : Json) (events : List Json)
    (ok : (cold sid s clock).prepared = some events) (i : Nat) (e b : Json)
    (atPos : events[i]? = some e) (surface : Pure.trRole (kind e) ≠ "")
    (member : b ∈ ToolRecord.additions e) :
    kind e = "developer/message" ∧ ToolRecord.nonempty b "toolName" = true ∧
    ToolRecord.own b "tool" = false ∧
    ∃ ref h d, ToolRecord.headerRef e = some ref ∧ ref < i ∧ s.negativeZeroHeaderRefs.contains i = false ∧
      events[ref]? = some h ∧ kind h = "request/header" ∧
      ToolRecord.matching h b = [d] ∧ ToolRecord.selectedDefinition h b = some d ∧ (val d "description").getStr?.isOk = true ∧
      (val d "parameters").getObj?.isOk = true ∧
      (ToolRecord.own d "deferLoading" = true → (val d "deferLoading").getBool?.toOption = some true) := by
  let base := s.persisted ++ (cold sid s clock).repairAppend
  have shape : events = base ++ (cold sid s clock).suffixAppend := (restored_history _ _ _ _ ok).2.2
  rw [shape] at atPos
  by_cases early : i < base.length
  · rw [List.getElem?_append_left early] at atPos
    have checked := ToolRecord.checked_at _ _ _ _ (prepared_facts _ _ _ _ ok).2.1.1 atPos
    obtain ⟨inside,add⟩ := List.mem_filter.mp member
    obtain ⟨dev,named,noInline⟩ := ToolRecord.change_requires_developer _ _ _ _ _ checked surface inside (.inl add)
    obtain ⟨ref,h,d,code,lt,sign,hist,tag,unique,rest⟩ :=
      ToolRecord.historical_definition _ _ _ _ _ checked dev member
    refine ⟨dev,named,noInline add,ref,h,d,code,lt,sign,?_,tag,unique,ToolRecord.selected_unique _ _ _ unique,rest⟩
    simpa only [shape,List.getElem?_append_left (lt_trans lt early)] using hist
  · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at atPos
    exact (surface (suffix_role _ _ _ _ (List.mem_of_getElem? atPos))).elim

end HarnessSecurity.ColdRestore
