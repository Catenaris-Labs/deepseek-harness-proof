import PiImageContext
import «DshResponsesImageProgram.types»

namespace HarnessSecurity.DshResponsesImages
open Lean PiImageContext ImageRequest

/-- The payload projection records the owning input item and the complete image object.
    Tool-call ID normalization can change IDs without changing these fields. -/
structure Field where
  owner : String
  part : Json
  deriving BEq

def imagePart (mt data : String) : Json :=
  Json.mkObj [("type", toJson Pure.driTag), ("detail", toJson Pure.driDetail),
    ("image_url", toJson (Pure.driUrl mt data))]

def carrier (customTool : String → Bool) (t : Turn) : String :=
  if Pure.driIsTool t.role then
    if customTool t.toolName then "custom_tool_call_output" else "function_call_output"
  else "user"

def fieldOf (owner : String) : Wire → Option Field
  | .inlineData mt data => some ⟨owner, imagePart mt data⟩
  | _ => none

/-- The user branch walks content in place. The tool branch first collects every
    image, then emits them after any combined text. The text prefix has no media field. -/
def toolImages : List Wire → List (String × String)
  | [] => []
  | .inlineData mt data :: tail => (mt,data) :: toolImages tail
  | _ :: tail => toolImages tail

def turnFields (customTool : String → Bool) (t : Turn) : List Field :=
  match t.content with
  | .string _ => []
  | .parts ws =>
    let owner := carrier customTool t
    if Pure.driIsTool t.role then
      (toolImages ws).map fun (mt,data) => ⟨owner,imagePart mt data⟩
    else ws.filterMap (fieldOf owner)

private theorem collected_tool_fields (owner : String) (ws : List Wire) :
    ((toolImages ws).map fun (mt,data) => Field.mk owner (imagePart mt data)) =
      ws.filterMap (fieldOf owner) := by
  induction ws with
  | nil => rfl
  | cons w tail ih => cases w <;> simp only [toolImages,List.map_cons,List.filterMap_cons,fieldOf] <;> simp [ih]

private theorem filtered_fields (owner : String) (ws : List Wire) :
    (ws.filter ImageRequest.media).filterMap (fieldOf owner) = ws.filterMap (fieldOf owner) := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    cases w with
    | text _ => exact ih
    | file _ => exact ih
    | inlineData mt data => exact congrArg (List.cons ⟨owner,imagePart mt data⟩) ih

private theorem turn_fields_eq (customTool : String → Bool) (t : Turn) :
    turnFields customTool t = t.content.images.filterMap (fieldOf (carrier customTool t)) := by
  cases h : t.content with
  | string s => simp [turnFields,h,Content.images]
  | parts ws => simp only [turnFields,h,Content.images,filtered_fields,collected_tool_fields,ite_self]

/-- On a non-vision model the SDK replaces user and tool images with text before
    conversion. Synthetic missing results and system messages contribute no media. -/
def fields (vision : Bool) (customTool : String → Bool) (turns : List Turn) : List Field :=
  if vision then turns.flatMap (turnFields customTool) else []

theorem encoded_part (mt data : String) :
    imagePart mt data = Json.mkObj [("type", toJson "input_image"), ("detail", toJson "auto"),
      ("image_url", toJson ("data:" ++ mt ++ ";base64," ++ data))] := by
  simp [imagePart,Pure.driUrl,Pure.driTag,Pure.driDetail]

/-- JSON-valued sampling maps. The SDK spreads model, effective thinking-level and
    request entries in order before assigning the merged keys onto the body. -/
def inputKey (params : Json) : Option Json := (params.getObjVal? "input").toOption

def samplingInput (built model level request : Json) : Json :=
  (inputKey request).getD ((inputKey level).getD ((inputKey model).getD built))

theorem sampling_precedence (built model level request : Json) :
    samplingInput built model level request =
      (match inputKey request, inputKey level, inputKey model with
       | some value, _, _ | none, some value, _ | none, none, some value => value
       | none, none, none => built) := by
  cases h : inputKey request <;> cases j : inputKey level <;> cases k : inputKey model <;>
    simp [samplingInput,h,j,k]

theorem ordinary_input_preserved (built model level request : Json) (m : inputKey model = none)
    (l : inputKey level = none) (r : inputKey request = none) :
    samplingInput built model level request = built := by simp [samplingInput,m,l,r]

/-- Exact sequence equality preserves order and multiplicity, including two identical
    images on a single turn. -/
theorem ordered_fields (customTool : String → Bool) (turns : List Turn) :
    fields true customTool turns =
      turns.flatMap (fun t => t.content.images.filterMap (fieldOf (carrier customTool t))) := by
  unfold fields
  simp only [ite_true]
  exact congrArg (fun f => turns.flatMap f) (funext (turn_fields_eq customTool))

theorem field_iff (vision : Bool) (customTool : String → Bool) (turns : List Turn) (field : Field) :
    field ∈ fields vision customTool turns ↔ vision = true ∧
      ∃ t ∈ turns, ∃ mt data, Wire.inlineData mt data ∈ t.content.images ∧
        field = ⟨carrier customTool t, imagePart mt data⟩ := by
  cases vision with
  | false => simp [fields]
  | true =>
    simp only [fields,ite_true,true_and]
    constructor
    · intro h
      obtain ⟨t,mem,entry⟩ := List.mem_flatMap.mp h
      rw [turn_fields_eq] at entry
      obtain ⟨w,hit,eq⟩ := List.mem_filterMap.mp entry
      cases w with
      | text s => simp [fieldOf] at eq
      | file id => simp [fieldOf] at eq
      | inlineData mt data => exact ⟨t,mem,mt,data,hit,(Option.some.inj eq).symm⟩
    · rintro ⟨t,mem,mt,data,hit,rfl⟩
      apply List.mem_flatMap.mpr
      refine ⟨t,mem,?_⟩
      rw [turn_fields_eq]
      exact List.mem_filterMap.mpr ⟨_,hit,rfl⟩

theorem request_field_source (vision store nativeSystem : Bool) (tools : List String)
    (lim : Bounds) (access : Access) (backend : Json → PiImageContext.Reply) (ms : List Json)
    (out : List Turn) (ok : run vision store nativeSystem tools lim access backend ms = some out)
    (customTool : String → Bool) (field : Field) (member : field ∈ fields vision customTool out) :
    ∃ t ∈ out, ∃ r ∈ refs ms, ∃ chosen ∈ calls vision store backend ms, ∃ v n,
      lastRef (refs ms) (idOf r) = some chosen ∧ idOf chosen = idOf r ∧
      backend chosen = .ready v n ∧ field = ⟨carrier customTool t, imagePart v.mediaType (base64 v.bytes)⟩ := by
  obtain ⟨_,t,mem,mt,data,hit,rfl⟩ := (field_iff ..).mp member
  obtain ⟨r,ret,chosen,call,v,n,last,id,reply,eq⟩ := dispatched_image _ _ _ _ _ _ _ _ _ ok t mem _ hit
  cases eq
  exact ⟨t,mem,r,ret,chosen,call,v,n,last,id,reply,rfl⟩

theorem no_retained_request_fields (vision store nativeSystem : Bool) (tools : List String)
    (lim : Bounds) (access : Access) (backend : Json → PiImageContext.Reply) (ms : List Json)
    (noneRetained : refs ms = []) (out : List Turn)
    (ok : run vision store nativeSystem tools lim access backend ms = some out)
    (customTool : String → Bool) : fields vision customTool out = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro field mem
  obtain ⟨_,_,r,ret,_⟩ := request_field_source _ _ _ _ _ _ _ _ _ ok _ field mem
  simp [noneRetained] at ret

private theorem table_member (rs : List Json) (key : String) (r : Json)
    (hit : collect (fun _ => none) rs key = some r) : r ∈ ordered rs := by
  have last : lastRef rs key = some r := by
    rw [collect_lookup] at hit
    cases h : lastRef rs key <;> simp_all
  have same : idOf r = key := by simpa using List.find?_some last
  exact (ordered_last rs r).mpr (same ▸ last)

private theorem all_agree (rs : List Json) (f g : Json → Bool) (h : ∀ r ∈ rs, f r = g r) :
    rs.all f = rs.all g := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,h r (by simp),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Changing replies for any references outside this request's actual Map values
    preserves failure/success and every projected user/tool turn, including text.
    Access metadata and all other inputs are held fixed. -/
theorem unselected_replies_private (vision store sys : Bool) (tools : List String)
    (lim : Bounds) (access : Access) (a b : Json → PiImageContext.Reply) (ms : List Json)
    (agree : ∀ r ∈ ordered (refs ms), a r = b r) :
    run vision store sys tools lim access a ms = run vision store sys tools lim access b ms := by
  let rs := refs ms
  have picked : ∀ k r, collect (fun _ => none) rs k = some r → a r = b r :=
    fun k r hit => agree r (table_member rs k r hit)
  have ready := all_agree (ordered rs) (fun r => (value (a r)).isSome)
    (fun r => (value (b r)).isSome) (fun r hr => congrArg (fun x => (value x).isSome) (agree r hr))
  have versions : (fun k => (collect (fun _ => none) rs k).bind (fun r => value (a r))) =
      (fun k => (collect (fun _ => none) rs k).bind (fun r => value (b r))) := by
    funext k
    cases h : collect (fun _ => none) rs k with
    | none => rfl
    | some r => simp [picked k r h]
  have budgets : overBudget rs lim a = overBudget rs lim b := by
    unfold overBudget
    apply congrArg (budgetCount _)
    apply List.map_congr_left
    intro r _
    cases h : collect (fun _ => none) rs (idOf r) with
    | none => rfl
    | some x => simp [picked (idOf r) x h]
  have env : resolver access a rs = resolver access b rs := by
    unfold resolver
    rw [versions]
  simp only [rs] at ready budgets env
  simp only [run,ready,budgets,env]

theorem unselected_wire_private (vision store sys : Bool) (tools : List String)
    (lim : Bounds) (access : Access) (a b : Json → PiImageContext.Reply) (ms : List Json)
    (agree : ∀ r ∈ ordered (refs ms), a r = b r) (customTool : String → Bool) :
    (run vision store sys tools lim access a ms).map (fields vision customTool) =
    (run vision store sys tools lim access b ms).map (fields vision customTool) := by
  rw [unselected_replies_private _ _ _ _ _ _ _ b _ agree]

theorem restored_request_field (sid : String) (s : ColdRestore.Source) (clock : Json) (events : List Json)
    (ready : (ColdRestore.cold sid s clock).prepared = some events) (signs : List Nat)
    (stock : s.stockImageSigns = some signs) (vision store nativeSystem : Bool) (tools : List String)
    (lim : Bounds) (access : Access) (backend : Json → PiImageContext.Reply) (customTool : String → Bool) :
    ∃ ms, ColdRestore.stockMessages sid s clock = some ms ∧
      ∀ out, run vision store nativeSystem tools lim access backend ms = some out →
        ∀ field ∈ fields vision customTool out, ∃ t ∈ out, ∃ r ∈ refs ms,
          ∃ chosen ∈ calls vision store backend ms, ∃ v n, lastRef (refs ms) (idOf r) = some chosen ∧
            idOf chosen = idOf r ∧ backend chosen = .ready v n ∧
            field = ⟨carrier customTool t, imagePart v.mediaType (base64 v.bytes)⟩ := by
  obtain ⟨_,_,hm⟩ := ColdRestore.prepared_stock_messages _ _ _ _ ready _ stock
  exact ⟨_,hm,fun _ ok _ member => request_field_source _ _ _ _ _ _ _ _ _ ok _ _ member⟩

end HarnessSecurity.DshResponsesImages
