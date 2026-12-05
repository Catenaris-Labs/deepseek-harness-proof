import ColdRestore
import UploadIndex
import «ImageRequestProgram.types»

namespace HarnessSecurity.ImageRequest
open Lean Fork

/-- Session JSON strings use RestoreHeader's injective UTF-16 code-unit embedding.
    JS JSON.stringify escapes an unpaired surrogate and copies valid pairs. -/
private def unit (c : Char) := if c.toNat < 0xd800 then c.toNat else c.toNat - 0x800
private def hex (d : Nat) := Char.ofNat (if d < 10 then 48+d else 87+d)
private def escapedUnit (n : Nat) := String.ofList ['\\','u',hex (n/4096),hex (n/256%16),hex (n/16%16),hex (n%16)]
private def quoteUnits : List Char → String
  | [] => ""
  | x :: xs =>
    if 0xd800 ≤ unit x ∧ unit x < 0xdc00 then
      match xs with
      | y :: ys =>
        if 0xdc00 ≤ unit y ∧ unit y < 0xe000 then String.ofList [x,y] ++ quoteUnits ys
        else escapedUnit (unit x) ++ quoteUnits (y::ys)
      | [] => escapedUnit (unit x)
    else if 0xdc00 ≤ unit x ∧ unit x < 0xe000 then escapedUnit (unit x) ++ quoteUnits xs
    else PiJSONWire.escapeChar x ++ quoteUnits xs

def quoted (s : String) := "\"" ++ quoteUnits s.toList ++ "\""
def idOf (attachment : Json) := txt attachment "attachmentId"
def nameOf (r : Json) := if ToolRecord.own r "name" then Pure.irqNamed (quoted (txt r "name")) (idOf r) else idOf r
def accessText (r : Json) (path : String) := Pure.irqAccess (quoted path) (toString (nat r "width"))
  (toString (nat r "height")) (txt r "mediaType") (Pure.irqExtension (txt r "mediaType"))

abbrev Access := Json → Option String

def placeholder (access : Access) (r : Json) :=
  let label := Pure.irqIdentity (nameOf r)
  match access r with
  | none => Pure.irqNoPath label
  | some p => Pure.irqWithPath label (accessText r p)

/-- The stock adapter resolves an access path only when the attachment store exists. -/
def providerAccess (store : Bool) (resolve : Access) : Access := if store then resolve else fun _ => none

theorem missing_store_text (resolve : Access) (r : Json) :
    placeholder (providerAccess false resolve) r = Pure.irqNoPath (Pure.irqIdentity (nameOf r)) := rfl

def strictFlag : Json → Bool | .bool v => v | _ => false
def omitted (b : Json) := Pure.irqOmit (kind b) (strictFlag (val b "offloaded"))
def attachment (b : Json) := val b "attachment"
def textBlock (s : String) := Json.mkObj [("type",.str "text"),("text",.str s)]

def project (access : Access) (b : Json) := if omitted b then textBlock (placeholder access (attachment b)) else b
def ref? (b : Json) : Option Json := if kind b == "image" then some (attachment b) else none
def retained (b : Json) := if omitted b then none else ref? b

structure Message where
  raw : Json
  blocks : List Json

def blocks (m : Json) := arr (val m "content")
def projected (access : Access) (ms : List Json) : List Message :=
  ms.map fun m => ⟨m,(blocks m).map (project access)⟩
def readable (ms : List Message) := ms.flatMap fun m => m.blocks.filterMap ref?
def retainedRefs (ms : List Json) := ms.flatMap fun m => (blocks m).filterMap retained

private theorem text_kind (s : String) : kind (textBlock s) = "text" := rfl
private theorem text_value (s : String) : txt (textBlock s) "text" = s := rfl

theorem projected_occurrences (access : Access) (ms : List Json) :
    readable (projected access ms) = retainedRefs ms := by
  have each (b : Json) : ref? (project access b) = retained b := by
    by_cases h : omitted b <;> simp [project,retained,h,ref?,text_kind]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change ((blocks m).map (project access)).filterMap ref? ++ readable (projected access ms) =
      (blocks m).filterMap retained ++ retainedRefs ms
    simp [List.filterMap_map,each,ih]

/-- prepareImages selects the first retained reference per attachment id.
    Preparation is sequential. A failing read stops before the next id. -/
def firstReads (seen : List String) : List Json → List Json
  | [] => []
  | r::rs => if idOf r ∈ seen then firstReads seen rs else r :: firstReads (idOf r::seen) rs

def reads (access : Access) (ms : List Json) := firstReads [] (readable (projected access ms))

theorem first_reads_ids (seen : List String) (rs : List Json) (k : String) :
    k ∈ (firstReads seen rs).map idOf ↔ k ∉ seen ∧ k ∈ rs.map idOf := by
  induction rs generalizing seen with
  | nil => simp [firstReads]
  | cons r rs ih =>
    by_cases old : idOf r ∈ seen
    · simp [firstReads,old,ih]; grind
    · simp [firstReads,old,ih]; grind

theorem first_reads_unique (seen : List String) (rs : List Json) :
    ((firstReads seen rs).map idOf).Nodup := by
  induction rs generalizing seen with
  | nil => simp [firstReads]
  | cons r rs ih =>
    by_cases old : idOf r ∈ seen <;> simp [firstReads,old,ih,first_reads_ids]

theorem attachment_read_iff (access : Access) (ms : List Json) (id : String) :
    id ∈ (reads access ms).map idOf ↔ id ∈ (retainedRefs ms).map idOf := by
  simp [reads,projected_occurrences,first_reads_ids]

def attempts (ok : Json → Bool) : List Json → List Json
  | [] => []
  | r::rs => r :: (if ok r then attempts ok rs else [])

def admissible (vision store : Bool) (ms : List Message) :=
  (readable ms).isEmpty || (vision && store && ms.all fun m =>
    (m.blocks.filterMap ref?).isEmpty || ["user","tool"].contains (txt m.raw "role"))

def attempted (access : Access) (vision store : Bool) (ok : Json → Bool) (ms : List Json) :=
  if admissible vision store (projected access ms) then attempts ok (reads access ms) else []

private theorem attempts_subset (ok : Json → Bool) (rs : List Json) (r : Json) (h : r ∈ attempts ok rs) : r ∈ rs := by
  induction rs with
  | nil => simp [attempts] at h
  | cons x xs ih =>
    by_cases keep : ok x <;> simp [attempts,keep] at h
    · exact h.elim (fun eq => List.mem_cons.mpr (Or.inl eq)) (fun tail => List.mem_cons_of_mem _ (ih tail))
    · simp [h]

theorem attempted_only_retained (access : Access) (vision store : Bool) (ok : Json → Bool)
    (ms : List Json) (r : Json) (h : r ∈ attempted access vision store ok ms) :
    idOf r ∈ (retainedRefs ms).map idOf := by
  unfold attempted at h
  split at h
  · exact (attachment_read_iff ..).mp (List.mem_map.mpr ⟨r,attempts_subset _ _ _ h,rfl⟩)
  · simp at h

structure Version where
  mediaType : String
  width : Nat
  height : Nat
  bytes : List UInt8

structure Bounds where
  maxBytes : Option Nat := none
  maxImages : Option Nat := none
  byteQuantum : Nat := 1
  countQuantum : Nat := 1

/-- Fixed route configurations supply positive quanta and safe integer totals. -/
def roundUp (n quantum : Nat) := (n + quantum - 1) / quantum * quantum

def prefixCount (count bytes q : Nat) (seen sum : Nat) : List Nat → Nat
  | [] => seen
  | x::xs =>
    if seen ≥ count ∧ (bytes = 0 ∨ (if q = 1 then sum ≥ bytes else sum > bytes)) then seen
    else prefixCount count bytes q (seen+1) (sum+x) xs

def budgetCount (lim : Bounds) (lengths : List Nat) :=
  let count := lim.maxImages.elim 0 (fun cap => lengths.length - cap)
  let bytes := lim.maxBytes.elim 0 (fun cap => lengths.sum - cap)
  prefixCount (roundUp count lim.countQuantum) (roundUp bytes lim.byteQuantum) lim.byteQuantum 0 0 lengths

def needed (access : Access) (ms : List Json) (len : String → Nat) (lim : Bounds) (inlineData : Bool) :=
  let rs := readable (projected access ms)
  budgetCount lim (rs.map fun r => let n := len (idOf r); if inlineData then ((n+2)/3)*4 else n)

theorem budget_occurrences (access : Access) (ms : List Json) (len : String → Nat) (lim : Bounds) (mode : Bool) :
    needed access ms len lim mode = budgetCount lim ((retainedRefs ms).map fun r =>
      let n := len (idOf r); if mode then ((n+2)/3)*4 else n) := by
  simp only [needed,projected_occurrences]

/-- Files diagnostics retain occurrence order, with image numbering restarted at one for each message. -/
def positions (access : Access) (ms : List Json) : List (String × Nat × Nat) :=
  (projected access ms).zipIdx.flatMap fun (m,i) =>
    (m.blocks.filterMap ref?).zipIdx.map fun (r,k) => (idOf r,i+1,k+1)

private def digit (n : Nat) := Char.ofNat (if n < 26 then 65+n else if n < 52 then 97+n-26
  else if n < 62 then 48+n-52 else if n == 62 then 43 else 47)

def base64 : List UInt8 → String
  | [] => ""
  | [x] => String.ofList [digit (x.toNat/4),digit (x.toNat%4*16),'=','=']
  | [x,y] => String.ofList [digit (x.toNat/4),digit (x.toNat%4*16+y.toNat/16),digit (y.toNat%16*4),'=']
  | x::y::z::xs => String.ofList [digit (x.toNat/4),digit (x.toNat%4*16+y.toNat/16),
    digit (y.toNat%16*4+z.toNat/64),digit (z.toNat%64)] ++ base64 xs

def handleText (access : Access) (r : Json) (v : Version) :=
  let desc := Pure.irqPreview (nameOf r) (toString v.width) (toString v.height)
  match access r with
  | none => Pure.irqPreviewNoPath desc
  | some p => Pure.irqPreviewPath desc (accessText r p)

inductive Wire where
  | text (s : String)
  | file (id : String)
  | inlineData (mt body : String)
  deriving BEq, DecidableEq

structure Resolver where
  access : Access
  version : String → Option Version
  files : Option (String → Option String)

def encode (env : Resolver) (b : Json) : Option (List Wire) := do
  match kind b with
  | "text" => let s := txt b "text"; return if s.isEmpty then [] else [.text s]
  | "reasoning" | "tool-call" => return []
  | "image" =>
    let ref := attachment b
    let v ← env.version (idOf ref)
    let src ← match env.files with
      | none => some (Wire.inlineData v.mediaType (base64 v.bytes))
      | some ids => (ids (idOf ref)).map Wire.file
    return [.text (handleText env.access ref v),src]
  | _ => none

private theorem placeholder_nonempty (access : Access) (r : Json) : (placeholder access r).isEmpty = false := by
  unfold placeholder
  split <;> simp [Pure.irqNoPath,Pure.irqWithPath]

theorem marked_wire_text (env : Resolver) (b : Json) (marked : omitted b = true) :
    encode env (project env.access b) = some [.text (placeholder env.access (attachment b))] := by
  simp [project,marked,encode,text_kind,text_value,placeholder_nonempty]

def ObjectWF (b : Json) := ∃ fields, b = .obj fields ∧ fields.WF

private theorem get_field (fields : Std.TreeMap.Raw String Json compare) (k : String) :
    ((Json.obj fields).getObjVal? k).toOption = fields[k]? := by
  change (match fields.get? k with | some v => Except.ok v | none => Except.error _).toOption = fields.get? k
  cases fields.get? k <;> rfl

private theorem marked_lookup (b : Json) (wf : ObjectWF b) (k : String) :
    ((ImageOffload.mark b).getObjVal? k).toOption =
      if compare "offloaded" k = .eq then some (.bool true) else (b.getObjVal? k).toOption := by
  obtain ⟨fields,rfl,valid⟩ := wf
  change ((Json.obj (fields.insert "offloaded" (.bool true))).getObjVal? k).toOption = _
  rw [get_field,get_field,Std.TreeMap.Raw.getElem?_insert valid]

private theorem mark_facts (b : Json) (wf : ObjectWF b) (image : kind b = "image") :
    omitted (ImageOffload.mark b) = true ∧ attachment (ImageOffload.mark b) = attachment b := by
  have tag : kind (ImageOffload.mark b) = kind b := by
    unfold kind txt val
    rw [marked_lookup b wf]
    rfl
  have flag : val (ImageOffload.mark b) "offloaded" = .bool true := by
    unfold val
    rw [marked_lookup b wf]
    rfl
  refine ⟨by simp [omitted,tag,image,flag,Pure.irqOmit,strictFlag],?_⟩
  unfold attachment val
  rw [marked_lookup b wf]
  rfl

theorem selected_occurrence_wire (env : Resolver) (b : Json) (wf : ObjectWF b) (image : kind b = "image") :
    encode env (project env.access (ImageOffload.mark b)) =
      some [.text (placeholder env.access (attachment b))] := by
  obtain ⟨marked,ref⟩ := mark_facts b wf image
  rw [marked_wire_text _ _ marked,ref]

/-- Count occurrences, including repeated attachment ids. Each successful
    selection removes exactly one previously retained occurrence from preparation. -/
theorem scan_reduces_retained (n : Nat) (ws : List Nat) (before after : List Json)
    (scan : ImageOffload.Trace n ws before after)
    (valid : ∀ b ∈ before, kind b = "image" → ObjectWF b) :
    (after.filterMap retained).length + ws.length = (before.filterMap retained).length := by
  induction scan with
  | done => rfl
  | @other b n ws bs out h rest ih =>
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    cases v : retained b <;> simp [v] <;> omega
  | @skip b ws n bs out h later rest ih =>
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    cases v : retained b <;> simp [v] <;> omega
  | @change b n ws bs out image fresh rest ih =>
    have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    have marked := (mark_facts b (valid b (by simp) image) image).1
    have clear : strictFlag (val b "offloaded") = false := by
      cases v : val b "offloaded" <;> try rfl
      rename_i value
      cases value <;> simp_all [strictFlag]
    have old : retained b = some (attachment b) := by simp [retained,omitted,Pure.irqOmit,image,clear,ref?]
    have newFlag : retained (ImageOffload.mark b) = none := by simp [retained,marked]
    simp [old,newFlag]
    omega

theorem marked_independent_of_versions (left right : Resolver) (b : Json) (marked : omitted b = true)
    (path : left.access (attachment b) = right.access (attachment b)) :
    encode left (project left.access b) = encode right (project right.access b) := by
  rw [marked_wire_text _ _ marked,marked_wire_text _ _ marked]
  simp [placeholder,path]

def media : Wire → Bool
  | .text _ => false
  | _ => true

def versionSource (env : Resolver) (r : Json) : Option Wire := do
  let v ← env.version (idOf r)
  match env.files with
  | none => return .inlineData v.mediaType (base64 v.bytes)
  | some files => return .file (← files (idOf r))

/-- Only retained occurrences can contribute a media source to a successfully
    serialized user message or tool result. Equal bytes under two ids are allowed. -/
theorem encode_media (env : Resolver) (b : Json) (out : List Wire) (w : Wire)
    (ok : encode env (project env.access b) = some out) (member : w ∈ out) (isMedia : media w = true) :
    ∃ r, retained b = some r ∧ versionSource env r = some w := by
  by_cases marked : omitted b = true
  · rw [marked_wire_text _ _ marked] at ok
    cases Option.some.inj ok
    simp at member
    simp [member,media] at isMedia
  · simp [project,marked] at ok
    by_cases img : kind b = "image"
    · refine ⟨attachment b, by simp [retained,marked,ref?,img],?_⟩
      cases v : env.version (idOf (attachment b)) with
      | none => simp [encode,img,v] at ok
      | some version =>
        cases f : env.files with
        | none =>
          simp [encode,img,v,f] at ok
          subst out
          simp at member
          rcases member with h|h <;> subst w <;> simp_all [media,versionSource]
        | some files =>
          cases id : files (idOf (attachment b)) with
          | none => simp [encode,img,v,f,id] at ok
          | some fid =>
            simp [encode,img,v,f,id] at ok
            subst out
            simp at member
            rcases member with h|h <;> subst w <;> simp_all [media,versionSource]
    · unfold encode at ok
      split at ok
      · dsimp only at ok
        split at ok <;> cases Option.some.inj ok <;> simp_all [media]
      · cases Option.some.inj ok; simp at member
      · cases Option.some.inj ok; simp at member
      · contradiction
      · contradiction

/-- Each accepted input contributes one ordered list. The serializer merges
    adjacent user and tool turns, then moves tool results before ordinary user
    blocks. Nonempty assistant messages delimit these groups. -/
structure Group where
  results : List Wire := []
  users : List Wire := []
  complete : List Wire := []

def flush (s : Group) : Group := {complete := s.complete ++ s.results ++ s.users}

def encodeBlocks (env : Resolver) : List Json → Option (List Wire)
  | [] => some []
  | b :: bs => do
    let part ← encode env (project env.access b)
    return part ++ (← encodeBlocks env bs)

private theorem blocks_media (env : Resolver) (bs : List Json) (out : List Wire) (w : Wire)
    (ok : encodeBlocks env bs = some out) (member : w ∈ out) (isMedia : media w = true) :
    ∃ r ∈ bs.filterMap retained, versionSource env r = some w := by
  induction bs generalizing out with
  | nil =>
    cases Option.some.inj ok
    simp at member
  | cons b bs ih =>
    obtain ⟨part,one,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rcases List.mem_append.mp member with left|right
    · obtain ⟨r,ret,wire⟩ := encode_media _ _ _ _ one left isMedia
      exact ⟨r,List.mem_filterMap.mpr ⟨b,by simp,ret⟩,wire⟩
    · obtain ⟨r,mem,wire⟩ := ih tail rest right
      obtain ⟨b',atB,ret⟩ := List.mem_filterMap.mp mem
      exact ⟨r,List.mem_filterMap.mpr ⟨b',List.mem_cons_of_mem _ atB,ret⟩,wire⟩

def assistantEmits (m : Json) := (blocks m).any fun b =>
  kind b != "text" || txt b "text" != ""

/-- Observe media on successful serialization. The caller supplies the accepted
    history; tool-call correlation, route options and extension hooks are separate. -/
def wireMedia (env : Resolver) (s : Group) : List Json → Option (List Wire)
  | [] => some (flush s).complete
  | m :: ms => do
    let role := txt m "role"
    if role == "user" || role == "tool" then
      let out ← encodeBlocks env (blocks m)
      let images := out.filter media
      wireMedia env (if role == "tool" then {s with results := s.results ++ images}
        else {s with users := s.users ++ images}) ms
    else wireMedia env (if role == "assistant" && assistantEmits m then flush s else s) ms

private def InGroup (w : Wire) (s : Group) := w ∈ (flush s).complete

private theorem wire_origin (env : Resolver) (ms : List Json) (s : Group) (out : List Wire) (w : Wire)
    (ok : wireMedia env s ms = some out) (member : w ∈ out) :
    InGroup w s ∨ ∃ r ∈ retainedRefs ms, versionSource env r = some w := by
  induction ms generalizing s with
  | nil =>
    cases Option.some.inj ok
    exact .inl member
  | cons m ms ih =>
    have addTail (h : ∃ r ∈ retainedRefs ms, versionSource env r = some w) :
        ∃ r ∈ retainedRefs (m::ms), versionSource env r = some w := by
      obtain ⟨r,mem,src⟩ := h
      exact ⟨r,List.mem_append_right _ mem,src⟩
    unfold wireMedia at ok
    dsimp only at ok
    split at ok
    · obtain ⟨ws,run,rest⟩ := Option.bind_eq_some_iff.mp ok
      rcases ih _ rest with old|later
      · by_cases tool : txt m "role" == "tool"
        all_goals simp [InGroup,flush,tool] at old
        all_goals by_cases already : InGroup w s
        all_goals try exact .inl already
        all_goals have picked : w ∈ ws ∧ media w = true := by simp [InGroup,flush] at already; grind
        all_goals obtain ⟨r,mem,src⟩ := blocks_media _ _ _ _ run picked.1 picked.2
        all_goals exact .inr ⟨r,List.mem_append_left _ mem,src⟩
      · exact .inr (addTail later)
    · rcases ih _ ok with old|later
      · apply Or.inl
        split at old <;> simpa [InGroup,flush] using old
      · exact .inr (addTail later)

theorem serialized_media_has_retained_source (env : Resolver) (ms : List Json) (out : List Wire)
    (ok : wireMedia env {} ms = some out) (w : Wire) (member : w ∈ out) :
    ∃ r ∈ retainedRefs ms, versionSource env r = some w := by
  rcases wire_origin _ _ _ _ _ ok member with old|src
  · simp [InGroup,flush] at old
  · exact src

/-- Compose the stock restore with the candidate reference list used by prepareImages. -/
theorem cold_reads (sid : String) (s : ColdRestore.Source) (clock : Json) (events : List Json)
    (ready : (ColdRestore.cold sid s clock).prepared = some events) (signs : List Nat)
    (profile : s.stockImageSigns = some signs) (access : Access) :
    ∃ ms, ColdRestore.stockMessages sid s clock = some ms ∧
      ∀ id, id ∈ (reads access ms).map idOf ↔ id ∈ (retainedRefs ms).map idOf := by
  obtain ⟨view,_,same⟩ := ColdRestore.prepared_stock_messages _ _ _ _ ready _ profile
  exact ⟨_,same,fun id => attachment_read_iff _ _ id⟩

theorem cold_serialized_media (sid : String) (s : ColdRestore.Source) (clock : Json) (events : List Json)
    (ready : (ColdRestore.cold sid s clock).prepared = some events) (signs : List Nat)
    (profile : s.stockImageSigns = some signs) (env : Resolver) :
    ∃ ms, ColdRestore.stockMessages sid s clock = some ms ∧
      ∀ out, wireMedia env {} ms = some out → ∀ w ∈ out,
        ∃ r ∈ retainedRefs ms, versionSource env r = some w := by
  obtain ⟨ms,restored,_⟩ := cold_reads _ _ _ _ ready _ profile env.access
  exact ⟨ms,restored,fun out ok w mem => serialized_media_has_retained_source _ _ out ok w mem⟩

/-- Files and inline data use the same request version lookup. In Files mode
    its variant id also selects the row under the request's credential scope. -/
def filesResolver (access : Access) (versions : String → Option (Version × String))
    (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (credential : String) (stores : Authorization.Stores) (digest : String → String)
    (workers : List UploadIndex.Worker) : Resolver :=
  ⟨access, fun id => (versions id).map Prod.fst,
   some (UploadIndex.wireFile (Inference.stockGrant route parse credential stores).outcome digest
     (fun id => (versions id).map Prod.snd) workers)⟩

theorem restored_file_credential (sid : String) (s : ColdRestore.Source) (clock : Json) (events : List Json)
    (ready : (ColdRestore.cold sid s clock).prepared = some events) (signs : List Nat)
    (profile : s.stockImageSigns = some signs) (access : Access) (versions : String → Option (Version × String))
    (route : ModelListing.Route) (parse : String → Option Authorization.Url)
    (credential : String) (stores : Authorization.Stores) (digest : String → String)
    (workers : List UploadIndex.Worker) (bound : ∀ w ∈ workers, UploadIndex.Bound w.table) :
    let env := filesResolver access versions route parse credential stores digest workers
    ∃ ms, ColdRestore.stockMessages sid s clock = some ms ∧ ∀ out, wireMedia env {} ms = some out →
      ∀ file, Wire.file file ∈ out → ∃ r ∈ retainedRefs ms, ∃ w ∈ workers, ∃ v variant headers row,
        versions (idOf r) = some (v,variant) ∧ UploadIndex.selectedHeaders route stores credential headers ∧
        w.attachment = idOf r ∧ row.key = UploadIndex.stockKey digest headers variant ∧ row.file = file ∧
        (row ∈ w.first ∨ row ∈ w.last ∨ row = ⟨row.key,w.remote.file,w.remote.expiry⟩) := by
  let env := filesResolver access versions route parse credential stores digest workers
  obtain ⟨ms,restored,mediaFrom⟩ := cold_serialized_media _ _ _ _ ready _ profile env
  refine ⟨ms,restored,?_⟩
  intro out built file member
  obtain ⟨r,retainedAt,src⟩ := mediaFrom out built (.file file) member
  let ids := UploadIndex.wireFile (Inference.stockGrant route parse credential stores).outcome digest
    (fun id => (versions id).map Prod.snd) workers
  change (do
    let _ ← (versions (idOf r)).map Prod.fst
    let id ← ids (idOf r)
    return Wire.file id) = some (.file file) at src
  cases ver : versions (idOf r) with
  | none => simp [ver] at src
  | some pair =>
    have hit : ids (idOf r) = some file := by
      cases found : ids (idOf r) with
      | none => simp [ver,found] at src
      | some f =>
        have eq : f = file := by simpa [ver,found] using src
        simp [eq]
    obtain ⟨w,mem,variant,headers,row,tag,auth,key,scope,identity,origin⟩ :=
      UploadIndex.stock_wire_origin _ _ _ _ _ _ _ _ _ bound hit
    have same : pair.2 = variant := by simpa [ver] using tag
    exact ⟨r,retainedAt,w,mem,pair.1,variant,headers,row,by simp [ver,← same],auth,key,scope,identity,origin⟩

/-- Ordinary own JSON fields, with the base request as observed after contributor
    preparation. The booleans are the two JSON.stringify outcomes. -/
abbrev Fields := List (String × Json)

def payloadFields (base extra : Fields) (mergedOK baseOK : Bool) : Option Fields :=
  if extra.any (fun f => (base.lookup f.1).isSome) then none
  else if mergedOK then some (base ++ extra) else if baseOK then some base else none

theorem extension_base_field (base extra out : Fields) (mergedOK baseOK : Bool)
    (k : String) (v : Json) (field : base.lookup k = some v)
    (sent : payloadFields base extra mergedOK baseOK = some out) : out.lookup k = some v := by
  unfold payloadFields at sent
  split at sent
  · contradiction
  · split at sent
    · cases Option.some.inj sent
      simp [List.lookup_append,field]
    · split at sent
      · cases Option.some.inj sent
        exact field
      · contradiction

end HarnessSecurity.ImageRequest
