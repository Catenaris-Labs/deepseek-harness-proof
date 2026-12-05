import PiPayloadHook
import PiExtensions
import «PiBuiltinResourceProgram.types»

namespace HarnessSecurity.PiBuiltinHooks
open PiPayloadHook PiExtensions

/-- The fixed CLI's registry maps each builtin name to the events registered on
    successful factory initialization. Initialization failures contribute no entry. -/
def registrations (name : String) : Option (List String) :=
  (directRegistrations.find? (fun row => row.1 == name)).map Prod.snd

/-- Preserve the ordering and multiplicity of the selected paths. Load errors and
    extensions dropped by replacement resolution are absent from the runner. -/
def buckets (paths : List String) (kept : String → Bool) (event : String) :=
  ((builtinCalls registrations paths).filter (fun entry => kept entry.1)).map
    (fun entry => entry.2.filter (· == event))

private theorem absent_lookup (event : String)
    (absent : directRegistrations.all (fun row => !(row.2.contains event)) = true) (name : String) (events : List String)
    (taken : registrations name = some events) : event ∉ events := by
  obtain ⟨row, found, eq⟩ := Option.map_eq_some_iff.mp taken
  cases eq
  have mem := List.mem_of_find?_eq_some found
  have excludes := List.all_eq_true.mp absent row mem
  simpa using excludes

theorem unregistered_event_empty (event : String)
    (excluded : directRegistrations.all (fun row => !(row.2.contains event)) = true) (paths : List String) (kept : String → Bool) :
    (buckets paths kept event).any (fun group => !group.isEmpty) = false := by
  apply List.any_eq_false.mpr
  intro group member
  obtain ⟨entry, retained, rfl⟩ := List.mem_map.mp member
  have call := (List.mem_filter.mp retained).1
  obtain ⟨path, _, bind⟩ := List.mem_filterMap.mp call
  obtain ⟨events, found, pair⟩ := Option.map_eq_some_iff.mp bind
  cases pair
  have absent := absent_lookup event excluded _ _ found
  have filtered : events.filter (· == event) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro name mem
    obtain ⟨inside, cmp⟩ := List.mem_filter.mp mem
    exact absent ((beq_iff_eq.mp cmp) ▸ inside)
  simp [filtered]

theorem builtin_buckets_empty (paths : List String) (kept : String → Bool) :
    (buckets paths kept "before_provider_request").any (fun group => !group.isEmpty) = false :=
  unregistered_event_empty _ stock_direct_events paths kept

/-- Compose the fixed loader's actual selected builtin handlers with SDK argument
    selection. An external extension can participate when its own bucket is empty.
    Only the external portion needs this assumption. -/
theorem loader_to_sdk (paths : List String) (kept : String → Bool)
    (other : List (List String)) (external : other.any (fun group => !group.isEmpty) = false)
    (s : Heap × Root) (setup) (fx : Effects String Root Heap Error) :
    (dispatch (some (other ++ buckets paths kept "before_provider_request")) s setup fx).map
      (fun out => (out.1, sdkArg s.2 (some out.2))) = some s := by
  rw [no_handler _ _ _ _ (by simp [external,builtin_buckets_empty])]
  rfl

/-- With only builtin resources enabled there are no filesystem factory attempts,
    even when disabled entries, cached successes and failed preloads are present. -/
theorem no_file_factory (p : Paths) (pre : Bool) (disabled ok failed : List String)
    (rows : List PiExtensions.Entry) (closed : ∀ e ∈ rows, e.enabled = true → builtin (p.merge e.path) = true) :
    fileAttempts p pre disabled ok failed rows = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro file member
  obtain ⟨e, inside, enabled, physical, _⟩ := file_attempt_provenance _ _ _ _ _ _ _ member
  simp [closed e inside enabled] at physical

/-- Fresh CLI profile with no extra resource paths, filesystem extensions,
    inline factories, settings overrides or retained extensions from a prior run.
    All names are synthetic, so the path functions on this domain are identity. -/
def stockPaths : Paths := ⟨id, id, id, id, id⟩
def stockRows : List PiExtensions.Entry := directRegistrations.map (fun row =>
  ⟨Pure.builtinResourcePath Pure.piBuiltinPrefix row.1, Pure.builtinResourceSource,
   Pure.builtinResourceScope true, Pure.builtinResourceOrigin, Pure.builtinResourceDefault⟩)

theorem stock_has_no_file_factory (pre : Bool) (disabled ok failed : List String) :
    fileAttempts stockPaths pre disabled ok failed stockRows = [] := by
  apply no_file_factory
  intro e member _
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
  change (Pure.builtinResourcePath Pure.piBuiltinPrefix row.1).startsWith Pure.piBuiltinPrefix = true
  apply String.startsWith_string_iff.mpr
  exact ⟨row.1.toList, by simp [Pure.builtinResourcePath]⟩

open PiBody PiRequestTools PiJSONWire Pure in
theorem stock_tool_field (kept : String → Bool) (s : Heap × Root) (setup)
    (fx : Effects String Root Heap Error) (ops : PublicOps) (signed : Bool)
    (r : Request) (opts : Value) (k : Slot) (readFields : Heap → Root → Fields)
    (body : readFields s.1 s.2 = fields ops signed r opts) :
    let paths := remaining stockPaths [] [] (selection stockPaths false [] stockRows)
    (dispatch (some (buckets paths kept "before_provider_request")) s setup fx).map
      (fun out => (members (readFields out.1 (sdkArg s.2 (some out.2)))).lookup k.key) =
      some ((predicted ops signed r opts k).bind stringify) := by
  let paths := remaining stockPaths [] [] (selection stockPaths false [] stockRows)
  exact tool_field_at_sdk (some (buckets paths kept "before_provider_request")) fx setup s
    (builtin_buckets_empty paths kept) ops signed r opts k readFields body

open PiBody PiJSONWire Pure

/-- Bytes for the root passed to the SDK, before subsequent host mutation. -/
def sdkBytes (paths : List String) (kept : String → Bool) (s : Heap × Root) (setup)
    (fx : Effects String Root Heap Error) (read : Heap → Root → Value) :=
  (dispatch (some (buckets paths kept "before_provider_request")) s setup fx).map
    (fun out => text (read out.1 (sdkArg s.2 (some out.2))))

theorem builtin_sdk_bytes (paths : List String) (kept : String → Bool) (s : Heap × Root) (setup)
    (fx : Effects String Root Heap Error) (read : Heap → Root → Value) :
    sdkBytes paths kept s setup fx read = some (text (read s.1 s.2)) := by
  unfold sdkBytes
  rw [no_handler (some (buckets paths kept "before_provider_request")) s setup fx (builtin_buckets_empty paths kept)]
  rfl

/-- Vary the two private options together, allowing different states, roots and
    retained builtin factories. Equality of the credential class is necessary
    for this uniform guarantee because it controls public sampling defaults. -/
theorem credential_replacement (paths : List String) (left right : String → Bool)
    (a b : Heap × Root) (setup) (fx : Effects String Root Heap Error) (read : Heap → Root → Value)
    (ops : PublicOps) (r : Request) (fs : List (String × Value)) (key headers : Value)
    (sameClass : credentialClass r (.obj fs) =
      credentialClass r (((Value.obj fs).put "apiKey" key).put "headers" headers))
    (before : read a.1 a.2 = sourceRecord ops r (.obj fs))
    (after : read b.1 b.2 = sourceRecord ops r (((Value.obj fs).put "apiKey" key).put "headers" headers)) :
    sdkBytes paths left a setup fx read = sdkBytes paths right b setup fx read := by
  rw [builtin_sdk_bytes,builtin_sdk_bytes,before,after]
  unfold sourceRecord
  rw [sameClass,body_from_public_fields ops r _ _ (replace_credentials fs key headers)]

end HarnessSecurity.PiBuiltinHooks
