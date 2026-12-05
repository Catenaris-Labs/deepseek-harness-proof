import ImageRequest
import «PiImageContextProgram.types»

namespace HarnessSecurity.PiImageContext
open Lean Fork ImageRequest

def role (m : Json) := txt m "role"
def hasImage (m : Json) := (blocks m).any fun b => kind b == "image"
def toolChange (b : Json) := kind b == "tool-addition" || kind b == "tool-removal"

def supported (m : Json) :=
  !Pure.picMisplacedChange (role m) ((blocks m).any toolChange) &&
  !Pure.picBadImageRole (role m) (hasImage m) &&
  !Pure.picBadSystem (role m) ((blocks m).any (fun b => kind b != "text"))

def admitted (vision store : Bool) (ms : List Json) :=
  let contains := ms.any hasImage
  !Pure.picModelDenied contains vision && !Pure.picStoreMissing contains store && ms.all supported

def historyRows (ms : List Json) := ms.dropWhile fun m => role m == "system"
def refs (ms : List Json) := retainedRefs (historyRows ms)

theorem image_admission (vision store : Bool) (ms : List Json) (image : ms.any hasImage = true)
    (ok : admitted vision store ms = true) : vision = true ∧ store = true ∧ ms.all supported = true := by
  simpa [admitted,image,Pure.picModelDenied,Pure.picStoreMissing,and_assoc] using ok

/-- JS Map.set retains a key's insertion position and overwrites the value at that key. -/
abbrev Table := String → Option Json

def collect (old : Table) : List Json → Table
  | [] => old
  | r::rs => collect (fun k => if idOf r == k then some r else old k) rs

def lastRef (rs : List Json) (k : String) := rs.reverse.find? (fun r => idOf r == k)

theorem collect_lookup (rs : List Json) (old : Table) (k : String) :
    collect old rs k = (lastRef rs k).orElse (fun _ => old k) := by
  induction rs generalizing old with
  | nil => rfl
  | cons r rs ih =>
    simp only [collect,ih,lastRef,List.reverse_cons,List.find?_append,List.find?_cons,List.find?_nil]
    cases rs.reverse.find? (fun x => idOf x == k) <;> cases (idOf r == k) <;> rfl

def ordered (rs : List Json) :=
  (firstReads [] rs).map fun first => ((collect (fun _ => none) rs) (idOf first)).getD first

theorem collected_row (rs : List Json) (r : Json) (mem : r ∈ rs) :
    ∃ chosen, collect (fun _ => none) rs (idOf r) = some chosen ∧
      lastRef rs (idOf r) = some chosen ∧ idOf chosen = idOf r := by
  cases h : lastRef rs (idOf r) with
  | none =>
    have absent := List.find?_eq_none.mp h r (List.mem_reverse.mpr mem)
    simp at absent
  | some chosen =>
    have tag := List.find?_some h
    exact ⟨chosen,by simp [collect_lookup,h],rfl,by simpa using tag⟩

private theorem first_mem (rs : List Json) (seen : List String) (r : Json) (h : r ∈ firstReads seen rs) : r ∈ rs := by
  induction rs generalizing seen with
  | nil => simp [firstReads] at h
  | cons x xs ih =>
    by_cases known : idOf x ∈ seen
    · exact List.mem_cons_of_mem _ (ih _ (by simpa [firstReads,known] using h))
    · simp [firstReads,known] at h
      exact h.elim (fun eq => List.mem_cons.mpr (Or.inl eq)) (fun tail => List.mem_cons_of_mem _ (ih _ tail))

theorem ordered_keys (rs : List Json) : (ordered rs).map idOf = (firstReads [] rs).map idOf := by
  unfold ordered
  rw [List.map_map]
  apply List.map_congr_left
  intro r mem
  obtain ⟨chosen,hit,_,name⟩ := collected_row rs r (first_mem _ _ _ mem)
  simp [Function.comp_apply,hit,name]

theorem ordered_unique (rs : List Json) : ((ordered rs).map idOf).Nodup := by
  rw [ordered_keys]
  exact first_reads_unique _ _

theorem ordered_last (rs : List Json) (r : Json) :
    r ∈ ordered rs ↔ lastRef rs (idOf r) = some r := by
  constructor
  · intro h
    obtain ⟨first,mem,eq⟩ := List.mem_map.mp h
    obtain ⟨v,hit,last,name⟩ := collected_row rs first (first_mem _ _ _ mem)
    simp [hit] at eq
    simpa [← eq,name] using last
  · intro h
    have mem : r ∈ rs := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have key : idOf r ∈ (firstReads [] rs).map idOf :=
      (first_reads_ids ..).mpr ⟨by simp,List.mem_map.mpr ⟨r,mem,rfl⟩⟩
    obtain ⟨first,member,same⟩ := List.mem_map.mp key
    exact List.mem_map.mpr ⟨first,member,by simp [same,collect_lookup,h]⟩

/-- A synchronous exception in the map callback stops launching further reads.
    A rejected promise is already returned, so later map callbacks still run. -/
inductive Reply where
  | threw
  | rejected
  | ready (version : Version) (reportedBytes : Nat)

def returned : Reply → Bool | .threw => false | _ => true
def value : Reply → Option Version | .ready v _ => some v | _ => none

def calls (vision store : Bool) (backend : Json → Reply) (ms : List Json) :=
  if admitted vision store ms then attempts (fun r => returned (backend r)) (ordered (refs ms)) else []

theorem excluded_images_no_reads (vision store : Bool) (backend : Json → Reply) (ms : List Json)
    (image : ms.any hasImage = true) (denied : vision = false ∨ store = false) :
    calls vision store backend ms = [] := by
  have h : admitted vision store ms = false := by
    cases ok : admitted vision store ms with
    | false => rfl
    | true =>
      obtain ⟨v,s,_⟩ := image_admission vision store ms image ok
      rcases denied with f|f <;> simp_all
  simp [calls,h]

private theorem attempts_all (rs : List Json) (p : Json → Bool) (h : ∀ r ∈ rs, p r = true) :
    attempts p rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [attempts,h r (by simp),ih (fun x hx => h x (by simp [hx]))]

theorem promise_launches (ms : List Json) (vision store : Bool) (backend : Json → Reply)
    (ok : admitted vision store ms = true)
    (asyncOnly : ∀ r ∈ ordered (refs ms), returned (backend r) = true) :
    calls vision store backend ms = ordered (refs ms) := by
  simp [calls,ok,attempts_all _ _ asyncOnly]

def resolver (access : Access) (backend : Json → Reply) (rs : List Json) : Resolver :=
  ⟨access,fun k => (collect (fun _ => none) rs k).bind (fun r => value (backend r)),none⟩

def declared (tools : List String) (b : Json) :=
  match kind b with
  | "text" | "tool-removal" => true
  | "tool-addition" => tools.contains (txt b "toolName")
  | _ => false

def textOf (bs : List Json) := String.join (bs.filterMap fun b =>
  if kind b == "text" then some (txt b "text") else none)

def initialPrompt (initial : String) (ms : List Json) :=
  String.intercalate "\n\n" ((initial :: ((ms.takeWhile fun m => role m == "system").map fun m => textOf (blocks m))).filter (· != ""))

/-- pi-ai discards other input block types, while text and images use the common
    exact handle and Base64 conversion. A version miss fails conversion. -/
def convertBlock (env : Resolver) (b : Json) : Option (List Wire) :=
  let projected := project env.access b
  if kind projected == "image" || kind projected == "text" then encode env projected else some []

def convertBlocks (env : Resolver) : List Json → Option (List Wire)
  | [] => some []
  | b::bs => do
    let part ← convertBlock env b
    return part ++ (← convertBlocks env bs)

inductive Content where
  | string (s : String)
  | parts (ws : List Wire)

def Content.images : Content → List Wire
  | .string _ => []
  | .parts ws => ws.filter ImageRequest.media

def contentOf (tool : Bool) (ws : List Wire) : Content :=
  if ws.any ImageRequest.media then .parts ws
  else
    let t := String.join (ws.filterMap fun | .text s => some s | _ => none)
    if tool then .parts [.text (if t.isEmpty then "(no output)" else t)] else .string t

structure Turn where
  role : String
  content : Content
  toolId : String := ""
  toolName : String := ""
  isError : Bool := false

abbrev Names := String → Option String

def namesAfter (names : Names) (m : Json) : Names :=
  (blocks m).foldl (fun acc b => if kind b == "tool-call" then
    fun id => if id == txt b "id" then some (txt b "name") else acc id else acc) names

/-- Observe all user and toolResult turns handed to pi-ai, including user-role
    fallback reminders. Assistant replay may supply names but emits no image block. -/
def turns (env : Resolver) (nativeSystem : Bool) (tools : List String) (names : Names) : List Json → Option (List Turn)
  | [] => some []
  | m::ms => do
    match role m with
    | "system" =>
      let t := textOf (blocks m)
      let tail ← turns env nativeSystem tools names ms
      if t.isEmpty || nativeSystem then return tail
      return {role := "user",content := .string ("<system-reminder>\n" ++ t.replace "</system-reminder>" "<\\/system-reminder>" ++ "\n</system-reminder>")} :: tail
    | "developer" =>
      guard ((blocks m).all (declared tools))
      turns env nativeSystem tools names ms
    | "assistant" => turns env nativeSystem tools (namesAfter names m) ms
    | _ =>
      let tool := role m == "tool"
      let ws ← convertBlocks env (blocks m)
      let id := if tool then txt m "toolCallId" else ""
      let t : Turn := {
        role := if tool then "toolResult" else "user"
        content := contentOf tool ws
        toolId := id
        toolName := if tool then (names id).getD "unknown" else ""
        isError := tool && strictFlag (val m "isError") }
      return t :: (← turns env nativeSystem tools names ms)

def reported : Reply → Nat | .ready _ n => n | _ => 0

def overBudget (rs : List Json) (lim : Bounds) (backend : Json → Reply) :=
  let lengths := rs.map fun r =>
    let n := ((collect (fun _ => none) rs (idOf r)).map (fun choice => reported (backend choice))).getD 0
    ((n+2)/3)*4
  budgetCount {lim with byteQuantum := 1} lengths

def run (vision store nativeSystem : Bool) (tools : List String) (lim : Bounds)
    (access : Access) (backend : Json → Reply) (ms : List Json) : Option (List Turn) := do
  guard (admitted vision store ms)
  let rs := refs ms
  guard ((ordered rs).all (fun r => (value (backend r)).isSome))
  let env := resolver access backend rs
  guard (overBudget rs lim backend == 0)
  turns env nativeSystem tools (fun _ => none) (historyRows ms)

private theorem content_images (tool : Bool) (ws : List Wire) :
    (contentOf tool ws).images = ws.filter ImageRequest.media := by
  unfold contentOf
  split
  · rfl
  · rename_i absent
    have empty : ws.filter ImageRequest.media = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w mem hit
      exact absent (List.any_eq_true.mpr ⟨w,mem,hit⟩)
    cases tool <;> simp [Content.images,ImageRequest.media,empty]

private theorem converted_source (env : Resolver) (bs : List Json) (ws : List Wire) (w : Wire)
    (ok : convertBlocks env bs = some ws) (member : w ∈ ws) (image : ImageRequest.media w = true) :
    ∃ r ∈ bs.filterMap retained, versionSource env r = some w := by
  induction bs generalizing ws with
  | nil =>
    cases Option.some.inj ok
    simp at member
  | cons b bs ih =>
    obtain ⟨part,one,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rcases List.mem_append.mp member with left|right
    · unfold convertBlock at one
      dsimp only at one
      split at one
      · obtain ⟨r,ret,hit⟩ := encode_media _ _ _ _ one left image
        exact ⟨r,List.mem_filterMap.mpr ⟨b,by simp,ret⟩,hit⟩
      · cases Option.some.inj one; simp at left
    · obtain ⟨r,mem,src⟩ := ih _ rest right
      obtain ⟨x,inTail,ret⟩ := List.mem_filterMap.mp mem
      exact ⟨r,List.mem_filterMap.mpr ⟨x,List.mem_cons_of_mem _ inTail,ret⟩,src⟩

private theorem turns_source (env : Resolver) (nativeSystem : Bool) (tools : List String)
    (names : Names) (ms : List Json) (ts : List Turn) (t : Turn) (w : Wire)
    (ok : turns env nativeSystem tools names ms = some ts) (member : t ∈ ts) (image : w ∈ t.content.images) :
    ∃ r ∈ retainedRefs ms, versionSource env r = some w := by
  induction ms generalizing names ts with
  | nil => cases Option.some.inj ok; simp at member
  | cons m ms ih =>
    have tail (ns : Names) (out : List Turn) (done : turns env nativeSystem tools ns ms = some out)
        (mem : t ∈ out) : ∃ r ∈ retainedRefs (m::ms), versionSource env r = some w := by
      obtain ⟨r,ret,source⟩ := ih ns out done mem
      exact ⟨r,List.mem_append_right _ ret,source⟩
    unfold turns at ok
    split at ok
    · obtain ⟨out,done,h⟩ := Option.bind_eq_some_iff.mp ok
      split at h
      · cases Option.some.inj h; exact tail _ _ done member
      · cases Option.some.inj h
        rcases List.mem_cons.mp member with eq|mem
        · subst t; simp [Content.images] at image
        · exact tail _ _ done mem
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
      exact tail _ _ done member
    · exact tail _ _ ok member
    · obtain ⟨ws,run,h⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨out,done,eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      rcases List.mem_cons.mp member with same|mem
      · subst t
        have hit : w ∈ ws.filter ImageRequest.media := by simpa only [content_images] using image
        obtain ⟨atW,media⟩ := List.mem_filter.mp hit
        obtain ⟨r,ret,src⟩ := converted_source _ _ _ _ run atW media
        exact ⟨r,List.mem_append_left _ ret,src⟩
      · exact tail _ _ done mem

theorem dispatched_image (vision store sys : Bool) (tools : List String) (lim : Bounds) (access : Access)
    (backend : Json → Reply) (ms : List Json) (out : List Turn)
    (ok : run vision store sys tools lim access backend ms = some out)
    (t : Turn) (member : t ∈ out) (w : Wire) (image : w ∈ t.content.images) :
    ∃ r ∈ refs ms, ∃ chosen ∈ calls vision store backend ms, ∃ v n,
      lastRef (refs ms) (idOf r) = some chosen ∧ idOf chosen = idOf r ∧
      backend chosen = .ready v n ∧ w = .inlineData v.mediaType (base64 v.bytes) := by
  unfold run at ok
  simp only [bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,gate,_,allReady,_,_,done⟩ := ok
  have granted : admitted vision store ms = true := by by_contra h; simp [guard,h] at gate
  have all : ∀ r ∈ ordered (refs ms), (value (backend r)).isSome = true := by
    by_contra h
    have neg : ¬(ordered (refs ms)).all (fun r => (value (backend r)).isSome) := by simpa using h
    simp [guard,neg] at allReady
  have launched := promise_launches ms vision store backend granted (fun r mem => by
    have v := all r mem
    cases h : backend r <;> simp_all [value,returned])
  obtain ⟨r,ret,src⟩ := turns_source _ _ _ _ _ _ _ _ done member image
  obtain ⟨chosen,table,last,same⟩ := collected_row (refs ms) r ret
  have inBatch := (ordered_last (refs ms) chosen).mpr (by simpa [same] using last)
  cases answer : backend chosen with
  | threw => simp [versionSource,resolver,table,answer,value] at src
  | rejected => simp [versionSource,resolver,table,answer,value] at src
  | ready v n =>
    have matchWire : Wire.inlineData v.mediaType (base64 v.bytes) = w := by
      simpa [versionSource,resolver,table,answer,value] using src
    exact ⟨r,ret,chosen,launched ▸ inBatch,v,n,last,same,answer,matchWire.symm⟩

theorem no_retained_media (vision store sys : Bool) (tools : List String) (lim : Bounds) (access : Access)
    (backend : Json → Reply) (ms : List Json) (empty : refs ms = []) (out : List Turn)
    (ok : run vision store sys tools lim access backend ms = some out) (t : Turn) (member : t ∈ out) :
    t.content.images = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hit
  obtain ⟨r,ret,_⟩ := dispatched_image _ _ _ _ _ _ _ _ _ ok t member w hit
  simp [empty] at ret

theorem restored_dispatch (sid : String) (s : ColdRestore.Source) (clock : Json) (events : List Json)
    (ready : (ColdRestore.cold sid s clock).prepared = some events) (signs : List Nat)
    (stock : s.stockImageSigns = some signs) (vision store sys : Bool) (tools : List String)
    (lim : Bounds) (access : Access) (backend : Json → Reply) :
    ∃ ms, ColdRestore.stockMessages sid s clock = some ms ∧
      ∀ out, run vision store sys tools lim access backend ms = some out →
        ∀ t ∈ out, ∀ w ∈ t.content.images, ∃ r ∈ refs ms, ∃ chosen ∈ calls vision store backend ms,
          ∃ v n, lastRef (refs ms) (idOf r) = some chosen ∧ idOf chosen = idOf r ∧
            backend chosen = .ready v n ∧ w = .inlineData v.mediaType (base64 v.bytes) := by
  obtain ⟨view,_,messages⟩ := ColdRestore.prepared_stock_messages _ _ _ _ ready _ stock
  exact ⟨_,messages,fun out ok t mem w hit => dispatched_image _ _ _ _ _ _ _ _ out ok t mem w hit⟩

end HarnessSecurity.PiImageContext
