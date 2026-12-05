import PiContextSecrecy
import «PiTriggerProgram.types»

namespace HarnessSecurity.PiCompactionTrigger
open Lean Fork PiContextProjection PiContextSecrecy

/-- Keep the parts read by the projected usage estimator. Every occurrence
    carries the id of its source entry, including two-message checkpoints. -/
structure Sample where
  id : String
  cost : Nat
  usage : Option Nat
  assistantStamp : Option Int
  system : Option Json
  deriving BEq

def sample (jsonUnits : Json → Nat) (id : String) (m : Json) : Sample :=
  let u := val m "usage"
  let total := Pure.ptUsage (nat u "totalTokens") (nat u "input") (nat u "output")
    (nat u "cacheRead") (nat u "cacheWrite")
  let use := role m == "assistant" && Pure.ptValid (txt m "stopReason") u.getObj?.isOk total
  ⟨id,tokens jsonUnits m,if use then some total.toNat else none,
   if role m = "assistant" then (val m "timestamp").getInt?.toOption else none,if role m = "system" then some m else none⟩

private def samples (cost : Json → Nat) (entries : List (Json × List Json)) :=
  entries.flatMap fun (e,ms) => ms.map (sample cost (txt e "id"))

structure Usage where
  total : Nat
  provider : Nat
  trailing : Nat
  index : Option Nat
  deriving BEq

def fromMessages (xs : List Sample) : Usage := Id.run do
  let some (s,i) := xs.zipIdx.reverse.find? (fun (v,_) => v.usage.isSome) |
    let total := (xs.map (·.cost)).sum
    return ⟨total,0,total,none⟩
  let trailing := ((xs.drop (i+1)).map (·.cost)).sum
  let previous := s.usage.getD 0
  return ⟨previous + trailing,previous,trailing,some i⟩

private abbrev Fields := List (String × Json)

private def put (key : String) (v : Json) : Fields → Fields
  | [] => [(key,v)]
  | (k,old)::xs => if k = key then (k,v)::xs else (k,old)::put key v xs

private def remove (k : String) (xs : Fields) := xs.filter (fun p => p.1 != k)

structure SystemState where
  text : List String := []
  sections : Fields := []
  tools : Fields := []
  stamp : Option Json := none

private def addSystem (s : SystemState) (m : Json) : SystemState :=
  let content := val m "content"
  let line := content.getStr?.toOption.getD (String.intercalate "\n"
    (((arr content).filter (fun b => kind b == "text")).map (fun b => txt b "text")))
  let fields := (val m "sections").getObj?.toOption.toList.flatMap (·.toList)
  let sections := fields.foldl (fun xs (k,v) => if let .null := v then remove k xs else put k v xs) s.sections
  let kept := (arr (val m "toolsRemoved")).foldl (fun xs t => remove (txt t "name") xs) s.tools
  let tools := (arr (val m "toolsAdded")).foldl (fun xs t => put (txt t "name") t xs) kept
  ⟨if line.isEmpty then s.text else line :: s.text,sections,tools,
   s.stamp.orElse fun _ => (m.getObjVal? "timestamp").toOption⟩

/-- getCurrentSystemMessage combines all system deltas into a single message
    for re-estimation after a compaction or edit invalidates old usage. -/
def currentSystem (ms : List Json) : Option Json :=
  let s := ms.foldl addSystem {}
  if s.stamp.isNone && s.tools.isEmpty then none else
    some (obj ([("role",toJson "system"),("content",toJson (String.intercalate "\n\n" s.text.reverse)),
      ("timestamp",s.stamp.getD (toJson 0))] ++
      (if s.sections.isEmpty then [] else [("sections",obj s.sections)]) ++
      (if s.tools.isEmpty then [] else [("toolsAdded",toJson (s.tools.map Prod.snd))])))

structure Key where
  id : String
  invalidates : Bool
  deriving BEq

def key (e : Json) : Key := ⟨txt e "id",Pure.ptInvalidates (kind e)⟩

def fresh (branch : List Key) (id : String) :=
  let used := if id.isEmpty then none else branch.findIdx? (fun k => k.id == id)
  let last := (branch.zipIdx.reverse.find? (fun (e,_) => e.invalidates)).map Prod.snd
  let index := fun (o : Option Nat) => (o.map Int.ofNat).getD (-1)
  Pure.ptFresh (index used) (index last)

def fallback (cost : Json → Nat) (xs : List Sample) : Usage :=
  let sys := (currentSystem (xs.filterMap (·.system))).map (tokens cost)
  let ordinary := ((xs.filter (fun s => s.system.isNone)).map (·.cost)).sum
  let total := sys.getD 0 + ordinary
  ⟨total,0,total,none⟩

def projectedUsage (cost : Json → Nat) (branch : List Key) (xs : List Sample) :=
  let raw := fromMessages xs
  let source := raw.index.bind (fun i => xs[i]?)
  if source.any (fun s => fresh branch s.id) then raw else fallback cost xs

def onPath (millis : String → Json) (cost : Json → Nat) (path : List Json) :=
  projectedUsage cost (path.map key) (samples cost (projectPath millis path).entries)

def exceeds (count : Nat) (window reserve : Int) (enabled : Bool) :=
  !Pure.ptNoWindow window && Pure.ptThreshold enabled count window reserve

theorem fresh_read_keeps_provider (cost : Json → Nat) (branch : List Key) (xs : List Sample)
    (i : Nat) (s : Sample) (last : (fromMessages xs).index = some i) (found : xs[i]? = some s)
    (accepted : fresh branch s.id = true) : projectedUsage cost branch xs = fromMessages xs := by
  simp [projectedUsage,last,found,accepted]

theorem invalidated_usage_recounted (cost : Json → Nat) (branch : List Key) (xs : List Sample)
    (i : Nat) (s : Sample) (last : (fromMessages xs).index = some i) (found : xs[i]? = some s)
    (stale : fresh branch s.id = false) :
    projectedUsage cost branch xs = fallback cost xs ∧ (projectedUsage cost branch xs).index = none := by
  simp [projectedUsage,last,found,stale,fallback]

/-- Appending an edit or checkpoint invalidates every earlier usage anchor,
    including an anchor whose id also occurs on the new row. -/
theorem last_change_invalidates (branch : List Key) (change : Key)
    (invalidates : change.invalidates = true) (id : String) : fresh (branch ++ [change]) id = false := by
  have latest : ((branch ++ [change]).zipIdx.reverse.find? (fun (e,_) => e.invalidates)).map Prod.snd =
      some branch.length := by simp [List.zipIdx_append,List.reverse_append,invalidates]
  unfold fresh
  rw [latest]
  by_cases empty : id.isEmpty = true
  · simp [empty,Pure.ptFresh]
  · cases h : (branch ++ [change]).findIdx? (fun k => k.id == id) with
    | none => simp [empty,Pure.ptFresh]
    | some i =>
      obtain ⟨lt,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
      simp at lt
      simp [empty,Pure.ptFresh]
      omega

theorem last_change_recounts (cost : Json → Nat) (branch : List Key) (change : Key)
    (invalidates : change.invalidates = true) (xs : List Sample) :
    projectedUsage cost (branch ++ [change]) xs = fallback cost xs := by
  dsimp only [projectedUsage]
  cases (fromMessages xs).index.bind (fun i => xs[i]?) with
  | none => rfl
  | some s => simp [last_change_invalidates branch change invalidates]

theorem threshold_iff (count : Nat) (window reserve : Int) (enabled : Bool) :
    exceeds count window reserve enabled = true ↔
      0 < window ∧ enabled = true ∧ (count : Int) > window - reserve := by
  simp [exceeds,Pure.ptNoWindow,Pure.ptThreshold]

private theorem sample_equal (cost : Json → Nat) (id : String) (l r : Json) (same : MessagePair l r) :
    sample cost id l = sample cost id r := by
  rcases same with rfl | ⟨x,y⟩
  · rfl
  simp [sample,x.1,y.1,(excluded_observation l x cost).2.1,(excluded_observation r y cost).2.1]

private theorem same_samples (cost : Json → Nat) {a b : List (Json × List Json)}
    (related : List.Forall₂ ProjectedPair a b) : samples cost a = samples cost b := by
  induction related with
  | nil => rfl
  | @cons l r ls rs pair _ tail =>
    obtain ⟨_,ids,msgs⟩ := pair
    have agree : ∀ {xs ys}, List.Forall₂ MessagePair xs ys → ∀ id,
        xs.map (sample cost id) = ys.map (sample cost id) := by
      intro xs ys h id
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons,sample_equal cost id _ _ h,ih]
    change (l.2.map (sample cost (txt l.1 "id")) ++ samples cost ls) = _
    rw [tail,ids,agree msgs]
    rfl

theorem selected_usage_private (millis : String → Json) (cost : Json → Nat) (a b : List Json)
    (h : List.Forall₂ StoredPair a b) : onPath millis cost a = onPath millis cost b := by
  have keys : a.map key = b.map key := by
    induction h with
    | nil => rfl
    | cons pair _ ih =>
      obtain ⟨rows,id⟩ := pair
      rcases rows with rfl | ⟨l,r,_,_⟩
      · simp only [List.map_cons,ih]
      · simp [key,id,l,r,ih]
  simp only [onPath,keys,same_samples cost (projected_rows millis h)]

theorem selected_threshold_private (millis : String → Json) (cost : Json → Nat) (a b : List Json)
    (h : List.Forall₂ StoredPair a b) (window reserve : Int) (enabled : Bool) :
    exceeds (onPath millis cost a).total window reserve enabled =
      exceeds (onPath millis cost b).total window reserve enabled := by
  rw [selected_usage_private millis cost a b h]

/-- Branch data inspected between the assistant and the latest session entry. -/
structure Boundary where
  id : String
  edit : Option (String × Bool)
  checkpoint : Option String
  deriving BEq

def boundary (e : Json) : Boundary :=
  ⟨txt e "id",
   if kind e = "context_edit" then some (txt e "targetId",val e "replacement" == .null) else none,
   if kind e = "compaction" then some (txt e "timestamp") else none⟩

/-- Source identity lookup, the selected physical model, and matching of the
    provider's error text are inputs to the post-response decision. -/
structure Check where
  assistantId : Option String
  stop : String
  timestamp : Int
  directUsage : Nat
  sameModel : Bool
  explicitError : Bool
  windowOverflow : Bool
  lengthRecovery : Bool
  attempted : Bool
  skipAborted : Bool
  enabled : Bool
  window : Int
  reserve : Int

inductive Action
  | skip | threshold | overflow | omitAndRetry | reportOverflow | reportLength
  deriving BEq, Repr

def decideAfter (millis : String → Json) (c : Check) (branch : List Boundary)
    (projectedIds : List (String × Bool)) (keptEdit : Bool) (estimate : Usage)
    (live : List Sample) : Action := Id.run do
  if !c.enabled || (c.skipAborted && c.stop == "aborted") then return .skip
  let checkpoint := branch.reverse.findSome? (·.checkpoint)
  let cutoff := checkpoint.bind fun s => (millis s).getInt?.toOption
  if cutoff.any (fun limit => c.timestamp <= limit) then return .skip
  let projected := c.assistantId.all fun id => projectedIds.contains (id,true)
  let atId := c.assistantId.bind fun id =>
    if id.isEmpty then none else branch.findIdx? (fun e => e.id == id)
  let subsequent := (atId.map fun i => branch.drop (i+1)).getD []
  let postEdit := subsequent.any (fun e => e.edit.isSome)
  let lastEdit := (subsequent.filterMap (·.edit)).reverse.find? (fun (target,_) => c.assistantId == some target)
  let retained := c.assistantId.isNone ||
    (!(subsequent.any (fun e => e.checkpoint.isSome)) && !(lastEdit.map Prod.snd).getD false)
  let overflow := Pure.ptOverflow c.sameModel (c.stop == "error" && c.explicitError) retained
    (projected && !postEdit) c.windowOverflow
  let length := Pure.ptLength c.sameModel projected c.lengthRecovery
  if overflow || length then
    if c.stop == "stop" then return .overflow
    if c.attempted then return if overflow then .reportOverflow else .reportLength
    return .omitAndRetry
  let mut count := c.directUsage
  if keptEdit then count := estimate.total
  else if c.stop == "error" || count == 0 then
    let actual := fromMessages live
    let stamp := actual.index.bind (fun i => live[i]?.bind (·.assistantStamp))
    if cutoff.any (fun limit => stamp.any (fun t => t <= limit)) then return .skip
    count := actual.total
  return if Pure.ptThreshold c.enabled count c.window c.reserve then .threshold else .skip

private def entryGate (e : Json × List Json) :=
  (txt e.1 "id",e.2.any (fun m => role m == "assistant"),kind e.1 == "context_edit")

def afterPath (millis : String → Json) (cost : Json → Nat) (path runtime : List Json) (c : Check) :=
  let gates := (projectPath millis path).entries.map entryGate
  decideAfter millis c (path.map boundary) (gates.map (fun (id,assistant,_) => (id,assistant)))
    (gates.any (fun (_,_,edit) => edit)) (onPath millis cost path) (runtime.map (sample cost ""))

private theorem gate_agrees {a b : Json × List Json} (h : ProjectedPair a b) :
    entryGate a = entryGate b := by
  obtain ⟨rows,id,messages⟩ := h
  have test : ∀ {xs ys}, List.Forall₂ MessagePair xs ys →
      xs.any (fun m => role m == "assistant") = ys.any (fun m => role m == "assistant") := by
    intro xs ys hm
    induction hm with
    | nil => rfl
    | cons p _ ih =>
      rcases p with rfl | ⟨x,y⟩
      · simp [ih]
      · simp [x.1,y.1,ih]
  rcases rows with eq | ⟨l,r,_,_⟩
  · simp only [entryGate,eq,test messages]
  · simp only [entryGate,id,l,r,test messages]

theorem after_private (millis : String → Json) (cost : Json → Nat)
    (a b liveA liveB : List Json) (path : List.Forall₂ StoredPair a b)
    (live : List.Forall₂ MessagePair liveA liveB) (c : Check) :
    afterPath millis cost a liveA c = afterPath millis cost b liveB c := by
  have bounds : a.map boundary = b.map boundary := by
    induction path with
    | nil => rfl
    | cons pair _ ih =>
      obtain ⟨rows,id⟩ := pair
      rcases rows with rfl | ⟨l,r,_,_⟩
      · simp [ih]
      · simp [boundary,l,r,id,ih]
  have gates : ∀ {xs ys}, List.Forall₂ ProjectedPair xs ys → xs.map entryGate = ys.map entryGate := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,gate_agrees h,ih]
  have runtime : liveA.map (sample cost "") = liveB.map (sample cost "") := by
    induction live with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons,sample_equal cost "" _ _ h,ih]
  simp only [afterPath,bounds,gates (projected_rows millis path),selected_usage_private millis cost _ _ path,runtime]

/-- JavaScript object identity is supplied by occurrence. Entries not of type
    message cannot match the branch scan. A live occurrence without a stored
    reference is mapped using the active projection's message positions. -/
structure Identity where
  cached : Option String
  sameBranchObject : Nat → Bool
  livePosition : Option Nat

private def locate (identity : Identity) (branch : List (String × Bool)) (ids : List String) :
    Option String := Id.run do
  if let some id := identity.cached then
    if id != "" then return some id
  if let some ((id,_),_) := branch.zipIdx.reverse.find? (fun ((_,isMsg),i) =>
      isMsg && identity.sameBranchObject i) then return some id
  return identity.livePosition.bind fun i => ids[i]?

def persistedId (millis : String → Json) (path : List Json) (identity : Identity) :=
  let branch := path.map fun e => (txt e "id",kind e == "message")
  let ids := (projectPath millis path).entries.flatMap fun (e,ms) => List.replicate ms.length (txt e "id")
  locate identity branch ids

theorem persisted_id_private (millis : String → Json) (a b : List Json)
    (h : List.Forall₂ StoredPair a b) (identity : Identity) :
    persistedId millis a identity = persistedId millis b identity := by
  have branch : a.map (fun e => (txt e "id",kind e == "message")) =
      b.map (fun e => (txt e "id",kind e == "message")) := by
    induction h with
    | nil => rfl
    | cons pair _ ih =>
      obtain ⟨rows,id⟩ := pair
      rcases rows with rfl | ⟨l,r,_,_⟩
      · simp [ih]
      · simp [l,r,id,ih]
  have ids : ∀ {xs ys}, List.Forall₂ ProjectedPair xs ys →
      (xs.flatMap fun (e,ms) => List.replicate ms.length (txt e "id")) =
      (ys.flatMap fun (e,ms) => List.replicate ms.length (txt e "id")) := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons pair _ ih => simp only [List.flatMap_cons,pair.2.1,pair.2.2.length_eq,ih]
  simp only [persistedId,branch,ids (projected_rows millis h)]

def afterLocated (millis : String → Json) (cost : Json → Nat) (path live : List Json)
    (identity : Identity) (c : Check) :=
  afterPath millis cost path live {c with assistantId := persistedId millis path identity}

theorem located_after_private (millis : String → Json) (cost : Json → Nat) (a b liveA liveB : List Json)
    (path : List.Forall₂ StoredPair a b) (live : List.Forall₂ MessagePair liveA liveB)
    (identity : Identity) (c : Check) :
    afterLocated millis cost a liveA identity c = afterLocated millis cost b liveB identity c := by
  simp only [afterLocated,persisted_id_private millis _ _ path,after_private millis cost _ _ _ _ path live]

end HarnessSecurity.PiCompactionTrigger
