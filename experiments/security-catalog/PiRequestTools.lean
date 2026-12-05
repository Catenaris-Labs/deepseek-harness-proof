import PiJSONWire

namespace HarnessSecurity.PiRequestTools
open PiBody PiJSONWire Pure

abbrev Fields := List (String × Value)

/-- An absent property and an own property containing JS undefined are distinct. -/
def overlay (before later : Option Value) : Option Value :=
  match later with | none => before | some v => some v

def lastField (key : String) : Fields → Option Value
  | [] => none
  | (k,v)::rest => overlay (if k = key then some v else none) (lastField key rest)

def layer (key : String) : Value → Option Value
  | .obj fs => lastField key fs | _ => none

private theorem assoc (a b c : Option Value) : overlay (overlay a b) c = overlay a (overlay b c) := by
  cases c <;> rfl

private theorem cmp (a b : String) : (a == b) = decide (b = a) := by
  by_cases h : a = b
  · subst b; simp
  · simp [beq_eq_false_iff_ne.mpr h,Ne.symm h]

private theorem lookup_set (fs : Fields) (key name : String) (v : Value) :
    (Value.setField name v fs).lookup key = if name = key then some v else fs.lookup key := by
  induction fs with
  | nil => by_cases h : name = key <;> simp_all [Value.setField,List.lookup_cons,cmp]
  | cons p rest ih =>
    rcases p with ⟨k,x⟩
    by_cases h : k = name <;> by_cases j : k = key <;> by_cases z : name = key <;>
      simp_all [Value.setField,List.lookup_cons,cmp]

private theorem lookup_fold (fs changes : Fields) (key : String) :
    (changes.foldl (fun s p => Value.setField p.1 p.2 s) fs).lookup key =
      overlay (fs.lookup key) (lastField key changes) := by
  induction changes generalizing fs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k,v⟩
    rw [List.foldl_cons,ih,lookup_set,lastField,← assoc]
    by_cases h : k = key <;> simp [h,overlay]

private theorem lookup_assign (fs : Fields) (patch : Value) (key : String) :
    (Value.assignFields fs patch).lookup key = overlay (fs.lookup key) (layer key patch) := by
  cases patch <;> first | rfl | exact lookup_fold ..

private theorem set_keys (fs : Fields) (k : String) (v : Value) :
    (Value.setField k v fs).map Prod.fst = if k ∈ fs.map Prod.fst then fs.map Prod.fst else fs.map Prod.fst ++ [k] := by
  induction fs with
  | nil => simp [Value.setField]
  | cons p rest ih =>
    by_cases eq : p.1 = k
    · simp [Value.setField,eq]
    · by_cases mem : k ∈ rest.map Prod.fst <;> simp [Value.setField,eq,Ne.symm eq,ih,mem]

private theorem unique_fold (fs changes : Fields) (unique : (fs.map Prod.fst).Nodup) :
    ((changes.foldl (fun s p => Value.setField p.1 p.2 s) fs).map Prod.fst).Nodup := by
  induction changes generalizing fs with
  | nil => exact unique
  | cons p rest ih =>
    apply ih
    rw [set_keys]
    split
    · exact unique
    · rename_i miss
      apply List.pairwise_append.mpr
      exact ⟨unique,by simp,by intro a ha b hb; obtain rfl := List.mem_singleton.mp hb; exact fun eq => miss (eq ▸ ha)⟩

private theorem unique_assign (fs : Fields) (v : Value) (unique : (fs.map Prod.fst).Nodup) :
    ((Value.assignFields fs v).map Prod.fst).Nodup := by
  cases v <;> first | exact unique | exact unique_fold _ _ unique

private theorem last_absent (fs : Fields) (key : String) (missing : key ∉ fs.map Prod.fst) :
    lastField key fs = none := by
  induction fs with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨k,v⟩
    simp only [List.map_cons,List.mem_cons,not_or] at missing
    simp [lastField,ih missing.2,Ne.symm missing.1,overlay]

private theorem last_lookup (fs : Fields) (key : String) (unique : (fs.map Prod.fst).Nodup) :
    lastField key fs = fs.lookup key := by
  induction fs with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨k,v⟩
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    by_cases h : key = k
    · subst key; simp [lastField,last_absent _ _ fresh,overlay]
    · simp [lastField,ih tail,List.lookup_cons,cmp,Ne.symm h,overlay]
      cases rest.lookup key <;> rfl

def levelLayer (model level : Value) :=
  (model.get "samplingParamsByThinkingLevel").atKey (clampLevel model level)

def chosen (key : String) (model level request : Value) : Option Value :=
  overlay (overlay (layer key (model.get "samplingParams")) (layer key (levelLayer model level))) (layer key request)

private theorem no_layer (v : Value) (empty : v.truth = false) (key : String) : layer key v = none := by
  cases v <;> simp_all [Value.truth,layer]

theorem sampling_priority (p : Prompt) (s : Bool) (model level request : Value) (key : String) :
    layer key (resolveSamplingParams p s model level request) = chosen key model level request := by
  let a := model.get "samplingParams"
  let b := levelLayer model level
  change layer key (if (if (if a.truth then a else b).truth then (if a.truth then a else b) else request).truth then
    ((Value.obj []).assign a |>.assign b |>.assign request) else .undef) =
    overlay (overlay (layer key a) (layer key b)) (layer key request)
  have composed : layer key (((Value.obj []).assign a |>.assign b |>.assign request)) =
      overlay (overlay (layer key a) (layer key b)) (layer key request) := by
    simp only [Value.assign_to_object]
    change lastField key _ = _
    rw [last_lookup _ _ (unique_assign _ _ (unique_assign _ _ (unique_assign _ _ (by simp))))]
    simp only [lookup_assign,List.lookup_nil]
    cases layer key a <;> rfl
  cases ha : a.truth <;> cases hb : b.truth <;> cases hr : request.truth <;>
    simp only [ha,hb,hr,Bool.false_eq_true,↓reduceIte]
  all_goals first | exact composed | rw [no_layer _ ha,no_layer _ hb,no_layer _ hr]; rfl

inductive Slot | tools | choice deriving DecidableEq

def Slot.key : Slot → String | .tools => "tools" | .choice => "tool_choice"

private theorem tokens (fs : Fields) (o : BodyOptions) (c b : Value) (k : Slot) :
    (responseApply_max_output_tokens fs o c b).lookup k.key = fs.lookup k.key := by
  cases k <;> unfold responseApply_max_output_tokens <;> dsimp only [Id.run,Pure.pure]
  all_goals repeat' split
  all_goals simp (config := {decide := true}) only [lookup_set,Slot.key,↓reduceIte]

private theorem temperature (fs : Fields) (o : BodyOptions) (b : Value) (k : Slot) :
    (responseApply_temperature fs o b).lookup k.key = fs.lookup k.key := by
  cases k <;> unfold responseApply_temperature <;> dsimp only [Id.run,Pure.pure]
  all_goals repeat' split
  all_goals simp (config := {decide := true}) only [lookup_set,Slot.key,↓reduceIte]

private theorem service (fs : Fields) (o : BodyOptions) (k : Slot) :
    (responseApply_service_tier fs o).lookup k.key = fs.lookup k.key := by
  cases k <;> unfold responseApply_service_tier <;> dsimp only [Id.run,Pure.pure]
  all_goals repeat' split
  all_goals simp (config := {decide := true}) only [lookup_set,Slot.key,↓reduceIte]

private theorem reasoning (fs : Fields) (model : Value) (o : BodyOptions) (e effort : Value) (k : Slot) :
    (responseApply_reasoning fs model o e effort).lookup k.key = fs.lookup k.key := by
  cases k <;> unfold responseApply_reasoning <;> dsimp only [Id.run,Pure.pure]
  all_goals repeat' split
  all_goals simp (config := {decide := true}) only [lookup_set,Slot.key,↓reduceIte]

def declared (v : Value) := if (v.get "length").greater (.num 0) then some v else none

def choice (o : BodyOptions) := if o.x_toolChoice.scalarEq .undef then none else some o.x_toolChoice

private theorem toolStep (fs : Fields) (v : Value) (k : Slot) :
    (responseApply_tools fs v).lookup k.key =
    overlay (fs.lookup k.key) (match k with | .tools => declared v | .choice => none) := by
  cases k <;> cases h : (v.get "length").greater (.num 0) <;>
    simp (config := {decide := true}) [Slot.key,declared,responseApply_tools,Value.truth,h,lookup_set,overlay]

private theorem choiceStep (fs : Fields) (o : BodyOptions) (k : Slot) :
    (responseApply_tool_choice fs o).lookup k.key =
    overlay (fs.lookup k.key) (match k with | .choice => choice o | .tools => none) := by
  cases k <;> cases h : o.x_toolChoice.scalarEq .undef <;>
    simp (config := {decide := true}) [Slot.key,choice,responseApply_tool_choice,Value.truth,h,lookup_set,overlay]

private theorem samplingStep (fs : Fields) (k : Slot) (v : Value) :
    (responseApply_sampling fs v).lookup k.key = overlay (fs.lookup k.key) (layer k.key v) := by
  cases h : v.truth with
  | false => simp [responseApply_sampling,h,no_layer _ h,overlay]
  | true => simp [responseApply_sampling,h,lookup_assign]

def promptOptions (compat grammar effort : Value) : Value :=
  ((((((Value.obj []).put "grammarToolInputProperties" grammar).put "supportsMidConvoSystemMessages"
    (compat.get "supportsMidConvoSystemMessages")).put "supportsAdditionalTools" (compat.get "supportsAdditionalTools")).put
    "supportsToolSearch" (compat.get "supportsToolSearch")).put "toolOptions" (((Value.obj []).put "supportsStrictMode"
      (compat.get "supportsStrictMode")).put "supportsOpenAIGrammarTools" (compat.get "supportsOpenAIGrammarTools"))).put
    "configurationUpdateEffort" effort

def thinking (o : BodyOptions) :=
  (o.x_reasoningEffort.coalesce (if o.x_reasoningSummary.truth then .str "medium" else .undef)).coalesce (.str "off")

def baseSlot (p : Prompt) (r : Request) (o : BodyOptions) (effort : Value) : Slot → Option Value
  | .tools =>
    declared ((p r.model r.context (.arr (piToolProviders.toList.map Value.str))
      (promptOptions r.compat r.grammar effort)).get "requestTools")
  | .choice => choice o

def fields (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) :=
  let o := readOptions ops.ambient opts
  buildParamsFields ops.prompt signed r.model r.context o r.compat r.grammar
    (getConfigurationUpdateEffort ops.prompt signed r.model o r.compat)

private theorem initial (k : Slot) (a b c d e f g : Value) :
    ([("model",a),("input",b),("stream",c),("prompt_cache_key",d),("prompt_cache_retention",e),
      ("prompt_cache_options",f),("store",g)] : Fields).lookup k.key = none := by cases k <;> rfl

private theorem firstLayer (v : Option Value) : overlay none v = v := by cases v <;> rfl

theorem request_slot (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (k : Slot) :
    let o := readOptions ops.ambient opts
    let effort := getConfigurationUpdateEffort ops.prompt signed r.model o r.compat
    (fields ops signed r opts).lookup k.key =
      overlay (baseSlot ops.prompt r o effort k) (chosen k.key r.model (thinking o) o.x_samplingParams) := by
  simp only [fields,buildParamsFields,Id.run,Pure.pure,samplingStep,reasoning,choiceStep,toolStep,
    service,temperature,tokens,sampling_priority,initial,firstLayer]
  cases k <;> simp only [baseSlot,thinking,promptOptions,firstLayer]
  rfl

private def Unique (fs : Fields) := (fs.map Prod.fst).Nodup

private theorem unique_set (fs : Fields) (k : String) (v : Value) (ok : Unique fs) :
    Unique (Value.setField k v fs) := unique_fold fs [(k,v)] ok

private theorem initial_unique (a b c d e f g : Value) :
    Unique [("model",a),("input",b),("stream",c),("prompt_cache_key",d),("prompt_cache_retention",e),
      ("prompt_cache_options",f),("store",g)] := by change (["model","input","stream","prompt_cache_key","prompt_cache_retention","prompt_cache_options","store"] : List String).Nodup; decide

private theorem unique_written (fs : Fields) (v : Value) (ok : Unique fs) :
    Unique (Value.assignFields fs v) := unique_assign _ _ ok

local macro "unique_step" fn:ident : tactic => `(tactic|
  (unfold $fn
   dsimp only [Id.run,Pure.pure]
   all_goals repeat' split
   all_goals repeat' first | assumption | apply unique_set | apply unique_written))

private theorem unique_max_output_tokens (fs : Fields) (o : BodyOptions) (c b : Value) (ok : Unique fs) :
    Unique (responseApply_max_output_tokens fs o c b) := by unique_step responseApply_max_output_tokens

private theorem unique_temperature (fs : Fields) (o : BodyOptions) (b : Value) (ok : Unique fs) :
    Unique (responseApply_temperature fs o b) := by unique_step responseApply_temperature

private theorem unique_service_tier (fs : Fields) (o : BodyOptions) (ok : Unique fs) :
    Unique (responseApply_service_tier fs o) := by unique_step responseApply_service_tier

private theorem unique_tools (fs : Fields) (v : Value) (ok : Unique fs) :
    Unique (responseApply_tools fs v) := by unique_step responseApply_tools

private theorem unique_tool_choice (fs : Fields) (o : BodyOptions) (ok : Unique fs) :
    Unique (responseApply_tool_choice fs o) := by unique_step responseApply_tool_choice

private theorem unique_reasoning (fs : Fields) (m : Value) (o : BodyOptions) (e effort : Value) (ok : Unique fs) :
    Unique (responseApply_reasoning fs m o e effort) := by unique_step responseApply_reasoning

private theorem unique_sampling (fs : Fields) (v : Value) (ok : Unique fs) :
    Unique (responseApply_sampling fs v) := by unique_step responseApply_sampling

private theorem unique_fields (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) :
    Unique (fields ops signed r opts) := by
  simp only [fields,buildParamsFields,Id.run,Pure.pure]
  apply unique_sampling
  apply unique_reasoning
  apply unique_tool_choice
  apply unique_tools
  apply unique_service_tier
  apply unique_temperature
  apply unique_max_output_tokens
  exact initial_unique ..

private theorem encoded_lookup (fs : Fields) (unique : Unique fs) (key : String) :
    (members fs).lookup key = (fs.lookup key).bind stringify := by
  induction fs with
  | nil => simp [members]
  | cons row tail ih =>
    rcases row with ⟨k,v⟩
    have ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have encoded := ih rest
    by_cases h : key = k
    · subst key
      have absent : tail.lookup k = none := by
        rw [← last_lookup _ _ rest,last_absent _ _ fresh]
      cases v <;> simp [members,stringify,encoded,absent]
    · have miss : (key == k) = false := beq_eq_false_iff_ne.mpr h
      cases v <;> simp [members,List.lookup_cons,miss,encoded]

def predicted (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (k : Slot) :=
  let o := readOptions ops.ambient opts
  let effort := getConfigurationUpdateEffort ops.prompt signed r.model o r.compat
  overlay (baseSlot ops.prompt r o effort k) (chosen k.key r.model (thinking o) o.x_samplingParams)

theorem encoded_slot (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (k : Slot) :
    (members (fields ops signed r opts)).lookup k.key = (predicted ops signed r opts k).bind stringify := by
  rw [encoded_lookup _ (unique_fields ..), request_slot]
  rfl

/-- With no sampling override on tools, nonempty compiled declarations survive
    in their original order. Empty declarations leave the field absent. -/
theorem history_tools (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (tools : List Value)
    (compiled : PiTranscript.declarations r.context (promptOptions r.compat r.grammar
      (getConfigurationUpdateEffort ops.prompt signed r.model (readOptions ops.ambient opts) r.compat)) = some tools)
    (untouched : chosen "tools" r.model (thinking (readOptions ops.ambient opts)) (readOptions ops.ambient opts).x_samplingParams = none) :
    (fields ops signed r opts).lookup "tools" = declared (.arr tools) := by
  rw [show "tools" = Slot.tools.key from rfl,request_slot]
  dsimp only [Slot.key,baseSlot]
  rw [untouched]
  unfold PublicOps.prompt at compiled
  simp only [overlay,PublicOps.prompt,PiTranscript.prepare,compiled]
  rfl

/-- Names and positions in a transmitted unoverridden nonempty list come
    from the replay-selected declarations in this request. -/
theorem advertised_names (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (tools sent : List Value)
    (compiled : PiTranscript.declarations r.context (promptOptions r.compat r.grammar
      (getConfigurationUpdateEffort ops.prompt signed r.model (readOptions ops.ambient opts) r.compat)) = some tools)
    (untouched : chosen "tools" r.model (thinking (readOptions ops.ambient opts)) (readOptions ops.ambient opts).x_samplingParams = none)
    (observed : (fields ops signed r opts).lookup "tools" = some (.arr sent)) :
    sent.map (fun t => t.get "name") = (PiTranscript.selected r.context (promptOptions r.compat r.grammar
      (getConfigurationUpdateEffort ops.prompt signed r.model (readOptions ops.ambient opts) r.compat))).map
        (fun p => p.2.get "name") := by
  rw [history_tools ops signed r opts tools compiled untouched] at observed
  unfold declared at observed
  split at observed
  · cases observed
    exact PiTranscript.selected_names_in_order _ _ _ compiled
  · contradiction

private theorem selected_result (xs : List α) (f : α → Option β) (out : List β)
    (ok : xs.mapM f = some out) (x : α) (mem : x ∈ xs) : ∃ v ∈ out, f x = some v := by
  induction xs generalizing out with
  | nil => simp at mem
  | cons head tail ih =>
    cases h : f head with
    | none => simp [List.mapM_cons,h] at ok
    | some v =>
      cases t : tail.mapM f with
      | none => simp [List.mapM_cons,h,t] at ok
      | some rest =>
        simp [List.mapM_cons,h,t] at ok
        subst out
        rcases List.mem_cons.mp mem with rfl | found
        · exact ⟨v,by simp,h⟩
        · obtain ⟨y,member,eq⟩ := ih rest t found
          exact ⟨y,by simp [member],eq⟩

/-- Follow a specific selected strict tool to its declaration in the final
    request array, including the compiled parameter restrictions. -/
theorem advertised_strict (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value)
    (tools sent : List Value) (tool params : Value) (name : String)
    (po : Value) (shape : po = promptOptions r.compat r.grammar
      (getConfigurationUpdateEffort ops.prompt signed r.model (readOptions ops.ambient opts) r.compat))
    (compiled : PiTranscript.declarations r.context po = some tools)
    (member : (name,tool) ∈ PiTranscript.selected r.context po)
    (kind : (tool.get "constrainedSampling").get "type" = .str "json_schema")
    (support : (((po.get "toolOptions").get "supportsStrictMode").coalesce (.bool true)).truth = true)
    (schema : PiStrictSchema.compile (tool.get "parameters") = some params)
    (untouched : chosen "tools" r.model (thinking (readOptions ops.ambient opts)) (readOptions ops.ambient opts).x_samplingParams = none)
    (observed : (fields ops signed r opts).lookup "tools" = some (.arr sent)) :
    ∃ v ∈ sent, v.get "name" = tool.get "name" ∧ v.get "strict" = .bool true ∧
      v.get "parameters" = params ∧ params.get "additionalProperties" = .bool false ∧
      params.get "required" = .arr ((PiStrictSchema.propertyNames (tool.get "parameters")).map Value.str) := by
  have history := history_tools ops signed r opts tools (shape ▸ compiled) untouched
  rw [history] at observed
  unfold declared at observed
  split at observed
  · cases observed
    obtain ⟨v,inside,converted⟩ := selected_result (PiTranscript.selected r.context po)
      (fun row => PiTranscript.convert (po.get "toolOptions") row.2) tools compiled (name,tool) member
    have strict := PiTranscript.strict_parameters (po.get "toolOptions") tool params kind support schema
    change PiTranscript.convert (po.get "toolOptions") tool = some v at converted
    rw [converted] at strict
    exact ⟨v,inside,PiTranscript.conversion_preserves_name _ _ _ converted,
      Option.some.inj strict.2,Option.some.inj strict.1,(PiStrictSchema.compiled_object _ _ schema).2⟩
  · contradiction

theorem last_request_wins (ops : PublicOps) (signed : Bool) (r : Request) (opts : Value) (k : Slot) (v : Value)
    (present : layer k.key (opts.get "samplingParams") = some v) :
    (fields ops signed r opts).lookup k.key = some v ∧
      (members (fields ops signed r opts)).lookup k.key = stringify v := by
  rw [encoded_slot,request_slot]
  simp only [predicted,chosen,readOptions,present,overlay,Option.bind_some]
  exact ⟨True.intro,True.intro⟩

/-- streamSimple first resolves the raw sampling options. buildParams then
    resolves them again with the actual effort and uses that first result as
    its request layer. An explicit undefined survives both object spreads. -/
def simplePriority (k : Slot) (model raw : Value) (bodyLevel : Value) :=
  overlay (overlay (layer k.key (model.get "samplingParams")) (layer k.key (levelLayer model bodyLevel)))
    (chosen k.key model ((raw.get "reasoning").coalesce (.str "off")) (raw.get "samplingParams"))

theorem simple_body_slot (ops : PublicOps) (signed : Bool) (r : Request) (raw opts : Value) (k : Slot)
    (transfer : opts.get "samplingParams" = simpleSampling ops.prompt signed r.model raw) :
    let o := readOptions ops.ambient opts
    let effort := getConfigurationUpdateEffort ops.prompt signed r.model o r.compat
    (members (fields ops signed r opts)).lookup k.key =
      (overlay (baseSlot ops.prompt r o effort k) (simplePriority k r.model raw (thinking o))).bind stringify := by
  rw [encoded_slot]
  dsimp only [predicted,simplePriority]
  have inner : layer k.key (readOptions ops.ambient opts).x_samplingParams =
      chosen k.key r.model ((raw.get "reasoning").coalesce (.str "off")) (raw.get "samplingParams") := by
    change layer k.key (opts.get "samplingParams") = _
    rw [transfer,simpleSampling,sampling_priority]
  simp only [chosen,inner]

theorem outbound_slot (ops : PublicOps) (r : Request) (opts : Value)
    (provider : r.model.get "provider" = .str PiResponses.stock.provider)
    (base : r.model.get "baseUrl" = .str PiResponses.stock.base) (c : PiRotation.Call)
    (locked : Option PiOAuth.Stored) (key : String) (resolved : PiRotation.access false c locked = some key)
    (selected : opts.get "apiKey" = .str key) (budget : Nat) (errors : List PiDeepSeek.Failure) (p : PiDeepSeek.Packet)
    (sent : p ∈ PiResponses.attempts PiResponses.stock (fun s => text (record ops r opts s)) false c locked budget errors)
    (k : Slot) : ∃ bodyFields, p.body = objectText bodyFields ∧
      bodyFields.lookup k.key = (predicted ops (credentialClass r opts) r opts k).bind stringify := by
  refine ⟨members (fields ops (credentialClass r opts) r opts),?_,encoded_slot ..⟩
  rw [delivered_body ops r opts text provider base c locked key resolved selected budget errors p sent]
  change text (.obj (fields ops (credentialClass r opts) r opts)) = _
  rw [text]

end HarnessSecurity.PiRequestTools
