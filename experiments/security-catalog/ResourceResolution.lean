import Remote
import Lean.Data.Json

namespace HarnessSecurity.Resolution
open Lean HarnessSecurity.Remote

/-- Callback outcomes distinguish a throw, JavaScript undefined, and a JSON
value (including null). Callback arguments are the validated wire values fixed
for this decision; any implementation of the callback may produce its outcome. -/
inductive ReadResult
  | threw
  | absent
  | value (v : Json)

def jsonId (v : Json) := v.getStr?.toOption

abbrev Ids := Option (List (Option String))
abbrev Args := String → Option Json

def readerIds (absent : Ids) : ReadResult → Ids
  | .threw => none
  | .absent => absent
  | .value (.arr vs) => if vs.isEmpty then none else some (vs.toList.map jsonId)
  | .value v => some [jsonId v]

def defaultIds : ReadResult → Ids
  | .threw | .value (.arr _) => none
  | .absent => some []
  | .value v => some [jsonId v]

def fieldValue (args : Args) (params : List String) (field : String) : ReadResult :=
  let picked := if params.contains field then args field else do
    let obj ← (params.filterMap args).find? (fun v => match v with | .obj _ => true | _ => false)
    obj.getObjVal? field |>.toOption
  match picked with
  | none => .absent
  | some v => .value v

/-- The registry and parameter descriptors are ordered as in the production
iterators. Lookup and context declarations carry the registry-resolved kind. -/
inductive DefaultSource
  | field (name : String)
  | resolver (answer : ReadResult)

structure Parameter where
  wire : String
  lookupKind : Option String

structure Plan where
  defaults : List (String × DefaultSource)
  contextKey : Option (String × String)
  parameters : List Parameter
  readers : List (String × ReadResult)

abbrev Sources := List (String × Ids)

/-- Map.set replaces the value but preserves the original insertion position. -/
def assign (key : String) (ids : Ids) : Sources → Sources
  | [] => [(key,ids)]
  | (k,v) :: rest => if k = key then (k,ids) :: rest else (k,v) :: assign key ids rest

private def addLookup (sources : Sources) (kind : String) (v : Option Json) :=
  let prior := (sources.lookup kind).join.getD []
  assign kind (some (prior ++ [v.bind jsonId])) sources

def defaultSources (p : Plan) (args : Args) : Sources :=
  p.defaults.map fun (kind,source) =>
    let answer := match source with
      | .field name => fieldValue args (p.parameters.map (·.wire)) name
      | .resolver result => result
    (kind,defaultIds answer)

def lookupSources (p : Plan) (args : Args) : Sources :=
  let context := match p.contextKey with
    | some (kind,wire) => addLookup [] kind (args wire)
    | none => []
  p.parameters.foldl (fun acc parameter =>
    match parameter.lookupKind, args parameter.wire with
    | some kind, some v => addLookup acc kind (some v)
    | _, _ => acc) context

def readerSources (p : Plan) : Sources :=
  p.readers.map fun (k,v) => (k, readerIds (some []) v)

def overlay (base edits : Sources) :=
  edits.foldl (fun acc (k,ids) => assign k ids acc) base

def selectedSources (p : Plan) (args : Args) : Sources :=
  overlay (overlay (overlay [] (defaultSources p args)) (lookupSources p args)) (readerSources p)

/-- Option (Option ...) distinguishes a missing registration from a registered
source that returned an invalid value. Such a failure does not fall back. -/
private theorem lookup_cons (k x : String) (v : Ids) (xs : Sources) :
    ((x,v) :: xs).lookup k = if x = k then some v else xs.lookup k := by
  by_cases h : x = k
  · subst x; simp [List.lookup]
  · simp [List.lookup, h, beq_false_of_ne (Ne.symm h)]

private theorem lookup_assign (src : Sources) (wanted k : String) (v : Ids) :
    (assign k v src).lookup wanted = if k = wanted then some v else src.lookup wanted := by
  induction src with
  | nil => by_cases h : k = wanted <;> simp [assign,lookup_cons,h]
  | cons item rest ih =>
    rcases item with ⟨name,ids⟩
    by_cases h : name = k <;> by_cases w : k = wanted <;>
      by_cases n : name = wanted <;> simp_all [assign,lookup_cons]

private theorem lookup_overlay (base edits : Sources) (k : String) :
    (overlay base edits).lookup k = ((edits.reverse.lookup k).orElse fun _ => base.lookup k) := by
  induction edits generalizing base with
  | nil => simp [overlay]
  | cons item rest ih =>
    rcases item with ⟨x,v⟩
    change (overlay (assign x v base) rest).lookup k = _
    rw [ih,lookup_assign]
    simp only [List.reverse_cons,List.lookup_append]
    cases r : rest.reverse.lookup k <;> by_cases h : x = k <;> simp [h,lookup_cons]

theorem source_precedence (p : Plan) (args : Args) (k : String) :
    (selectedSources p args).lookup k =
      ((readerSources p).reverse.lookup k).orElse fun _ =>
        ((lookupSources p args).reverse.lookup k).orElse fun _ => (defaultSources p args).reverse.lookup k := by
  simp [selectedSources,lookup_overlay]

def endpointResources (p : Plan) (args : Args) := callResources (selectedSources p args)

def notificationResources (readers : List (String × ReadResult)) :=
  if readers.isEmpty then some [global]
  else collectGroups (readers.map fun (k,v) => (k,readerIds none v))

theorem undefined_event_reader (kind : String) (rest : List (String × ReadResult)) :
    notificationResources ((kind,.absent) :: rest) = none := by rfl

theorem undefined_single_method_reader (kind : String) :
    callResources [(kind,readerIds (some []) .absent)] = some [global] := by rfl

theorem endpoint_nonempty (p : Plan) (args : Args) (rs : List Resource)
    (ok : endpointResources p args = some rs) : rs ≠ [] :=
  call_resources_nonempty _ _ ok

/-- The theorem begins at validated named wire arguments. Registry declarations
and clocked policy callback outcomes are explicit inputs. Empty resources cannot
let a guarded non-owner call pass by vacuous universal quantification. -/
theorem validated_gateway_iff (p : Plan) (args : Args) (a : String)
    (ordinary : a ≠ "remoteAccess/follow") (available : Bool) (snap : Snapshot) :
    gate false a (selectedSources p args) available snap = true ↔
    ∃ rs, endpointResources p args = some rs ∧ rs ≠ [] ∧ available = true ∧
      ∀ i r, rs[i]? = some r → permittedAt snap a i r := by
  simp only [gateway_iff,Bool.false_eq_true,false_or,ordinary]
  constructor
  · rintro ⟨rs,h,avail,all⟩
    exact ⟨rs,h,endpoint_nonempty _ _ _ h,avail,all⟩
  · rintro ⟨rs,h,_,avail,all⟩
    exact ⟨rs,h,avail,all⟩

/-- From validated gateway inputs to the two public fields of session/search.
The candidate sequence and hasMore are the actual index response, before row
authorization. Each disclosed position refers to the generation checked there. -/
theorem validated_session_search_iff (p : Plan) (args : Args) (available : Bool)
    (gatewayPolicy rowPolicy : Snapshot) (candidates output : List (Row String)) (more reported : Bool) :
    searchReply false "session/search" (selectedSources p args) available gatewayPolicy rowPolicy candidates more =
      some (output,reported) ↔
    (∃ rs, endpointResources p args = some rs ∧ rs ≠ [] ∧ available = true ∧
      ∀ i r, rs[i]? = some r → permittedAt gatewayPolicy "session/search" i r) ∧
      disclosed rowPolicy "session/search" 0 candidates = output ∧ more = reported := by
  have gateSpec := validated_gateway_iff p args "session/search" (by decide) available gatewayPolicy
  rw [← gateSpec]
  cases h : gate false "session/search" (selectedSources p args) available gatewayPolicy <;>
    simp [searchReply,h,searchHasMore,items_exact]

end HarnessSecurity.Resolution
