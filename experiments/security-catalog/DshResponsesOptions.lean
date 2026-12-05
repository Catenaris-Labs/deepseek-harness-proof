import DshResponsesImages
import DshCatalogRows
import «DshOptionProgram.types»

namespace HarnessSecurity.DshResponsesOptions
open Lean DshResponsesImages DshCatalogRows

/-- The presence flag is for the property named by this query. Reasoning additionally
    distinguishes the string "off" from an enabled, defined level. -/
def profileCase (key : String) (defined off : Bool) := Pure.dopProfile key defined off
def dispatchCase (key : String) (defined off : Bool) :=
  Pure.dopDispatch key (profileCase key defined off) defined

/-- applyAuth owns its three output properties even when the associated JS value is
    undefined. The OpenCode wrapper may additionally write the headers property. -/
def protocolOwn (route : String) (profile request : String → Bool) (off addHeader : Bool) (key : String) :=
  let dispatch := Pure.dopDispatch key (profileCase key (profile key) off) (request key)
  Pure.dopAuth key dispatch || (Pure.dopHeaderRoute route && addHeader && key == "headers")

theorem no_body_options (route : String) (profile request : String → Bool) (off header : Bool) :
    protocolOwn route profile request off header "onPayload" = false ∧
    protocolOwn route profile request off header "samplingParams" = false ∧
    protocolOwn route profile request off header "fetch" = false ∧
    protocolOwn route profile request off header "transformHeaders" = false := by
  simp [protocolOwn,profileCase,Pure.dopProfile,Pure.dopDispatch,Pure.dopAuth]

def modelSampling (row : Row) : Json := row.2.2.1
def byLevel (row : Row) := row.2.2.2
def selectedLevel (row : Row) (level : String) :=
  (((byLevel row).find? (fun p => p.1 == level)).map Prod.snd).getD Json.null

def clean (row : Row) : Bool :=
  (inputKey (modelSampling row)).isNone && (byLevel row).all (fun p => (inputKey p.2).isNone)

/-- A kernel computation over the pinned finite catalogue, including the values
    at every declared thinking level. No JavaScript test result is used as an axiom. -/
private theorem catalog_clean : rows.all clean = true := by decide

theorem stock_sampling_keys (row : Row) (member : row ∈ rows) (level : String) :
    inputKey (modelSampling row) = none ∧ inputKey (selectedLevel row level) = none := by
  have h := List.all_eq_true.mp catalog_clean row member
  obtain ⟨model,levels⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Option.isNone_iff_eq_none.mp model,?_⟩
  unfold selectedLevel
  cases e : (byLevel row).find? (fun p => p.1 == level) with
  | none => rfl
  | some p =>
    exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp levels p (List.mem_of_find?_eq_some e))

/-- Keep the input property of a sampling map. An explicit JSON null overrides
    earlier maps. A missing property allows the earlier value through. -/
def mergedKey (model level request : Json) : Option Json :=
  (inputKey request).orElse fun _ => (inputKey level).orElse fun _ => inputKey model

def keyMap : Option Json → Json
  | none => Json.null
  | some value => Json.mkObj [("input",value)]

/-- buildBaseOptions first merges the sampling maps. buildParams then merges
    them again with that result in the request position. An onPayload callback,
    if present, is observed by its net effect on input (including in-place edits). -/
def finalInput (row : Row) (built : Json) (simpleLevel providerLevel : String)
    (own : String → Bool) (requestSampling : Json) (payloadEffect : Json → Json) : Json :=
  let request := if own "samplingParams" then requestSampling else Json.null
  let base := keyMap (mergedKey (modelSampling row) (selectedLevel row simpleLevel) request)
  let assembled := samplingInput built (modelSampling row) (selectedLevel row providerLevel) base
  if own "onPayload" then payloadEffect assembled else assembled

theorem stock_input_preserved (row : Row) (member : row ∈ rows) (built : Json)
    (first second : String) (profile request : String → Bool) (off header : Bool)
    (extra : Json) (effect : Json → Json) :
    finalInput row built first second (protocolOwn row.1 profile request off header) extra effect = built := by
  obtain ⟨model,one⟩ := stock_sampling_keys row member first
  have two := (stock_sampling_keys row member second).2
  obtain ⟨callback,sampling,_⟩ := no_body_options row.1 profile request off header
  have nullKey : inputKey Json.null = none := rfl
  simp [finalInput,sampling,callback,mergedKey,model,one,two,nullKey,keyMap,samplingInput]

end HarnessSecurity.DshResponsesOptions
