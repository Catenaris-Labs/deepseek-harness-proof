import PiStrictSchema
import «PiTranscriptProgram.types»

namespace HarnessSecurity.PiTranscript
open PiBody Pure

def items : Value → List Value
  | .arr xs => xs
  | _ => []

/-- The runtime folds its caller's initial tools and system prompt into messages
    before invoking a provider. Other Context fields are dropped here. -/
def normalizeContext (context : Value) : Value :=
  let prompt := context.get "systemPrompt"
  let tools := items (context.get "tools")
  let rest := items (context.get "messages")
  let hasPrompt := match prompt with | .str s => !s.isEmpty | _ => false
  let head := Value.obj ([("role",.str "system"),("content",prompt.coalesce (.str ""))] ++
    (if tools.isEmpty then [] else [("toolsAdded",.arr tools)]) ++ [("timestamp",.num 0)])
  .obj [("messages",.arr (if hasPrompt || !tools.isEmpty then head :: rest else rest))]

def name (tool : Value) := match tool.get "name" with
  | .str s => s
  | _ => ""

def isSystem (msg : Value) := (msg.get "role").scalarEq (.str "system")

inductive Edit where
  | remove (key : String)
  | add (tool : Value)

def edits (msg : Value) : List Edit :=
  (items (msg.get "toolsRemoved")).map (fun t => .remove (name t)) ++
    (items (msg.get "toolsAdded")).map Edit.add

abbrev Table := List (String × Value)

def applyEdit (table : Table) : Edit → Table
  | .remove key => table.filter (fun p => decide (p.1 ≠ key))
  | .add tool => Value.setField (name tool) tool table

def replay (messages : List Value) :=
  ((messages.filter isSystem).flatMap edits).foldl applyEdit []

/-- Independent single-name specification. Later operations on this name
    supersede earlier ones even if other names are unchanged or reordered. -/
def onName (key : String) (old : Option Value) : Edit → Option Value
  | .remove k => if k = key then none else old
  | .add t => if name t = key then some t else old

def lookup (key : String) : Table → Option Value
  | [] => none
  | (k,v) :: rest => if k = key then some v else lookup key rest

private theorem lookup_remove (key k : String) (table : Table) :
    lookup key (table.filter (fun p => decide (p.1 ≠ k))) =
      (if k = key then none else lookup key table) := by
  induction table with
  | nil => simp [lookup]
  | cons p ps ih =>
    obtain ⟨j,v⟩ := p
    by_cases a : j = k <;> by_cases b : k = key <;>
      simp_all [List.filter, lookup]

private theorem lookup_add (key k : String) (v : Value) (table : Table) :
    lookup key (Value.setField k v table) =
      (if k = key then some v else lookup key table) := by
  induction table with
  | nil => simp [Value.setField,lookup]
  | cons p ps ih =>
    obtain ⟨j,u⟩ := p
    by_cases a : j = k <;> by_cases b : k = key <;> simp_all [Value.setField,lookup]

theorem replay_operations (table : Table) (key : String) (ops : List Edit) :
    lookup key (ops.foldl applyEdit table) = ops.foldl (onName key) (lookup key table) := by
  induction ops generalizing table with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons, ih]
    cases op <;> simp only [applyEdit,onName,lookup_remove,lookup_add]

theorem replay_history (messages : List Value) (key : String) :
    lookup key (replay messages) =
      ((messages.filter isSystem).flatMap edits).foldl (onName key) none :=
  replay_operations [] key _

theorem final_removal (table : Table) (before after : List Edit) (key : String)
    (unrelated : ∀ e ∈ after, ∀ old, onName key old e = old) :
    lookup key ((before ++ [Edit.remove key] ++ after).foldl applyEdit table) = none := by
  rw [replay_operations]
  simp [List.foldl_append,onName]
  induction after with
  | nil => rfl
  | cons e es ih =>
    simpa [unrelated e (by simp), List.foldl_cons] using ih (fun a h => unrelated a (by simp [h]))

theorem final_addition (table : Table) (before after : List Edit) (tool : Value)
    (unrelated : ∀ e ∈ after, ∀ old, onName (name tool) old e = old) :
    lookup (name tool) ((before ++ [Edit.add tool] ++ after).foldl applyEdit table) = some tool := by
  rw [replay_operations]
  simp [List.foldl_append,onName]
  induction after with
  | nil => rfl
  | cons e es ih =>
    simpa [unrelated e (by simp), List.foldl_cons] using ih (fun a h => unrelated a (by simp [h]))

/-- The Set of previously declared names survives removals; check for repeats
    within one message as well as across messages. -/
def note (s : List String × Bool) (t : Value) : List String × Bool :=
  (name t :: s.1, s.2 || s.1.contains (name t))

def cutoff (messages : List Value) (leading : Bool) : Nat := Id.run do
  let mut seen := []
  let mut folded := if leading then 1 else 0
  let mut index := 0
  for msg in messages do
    let removed := !(items (msg.get "toolsRemoved")).isEmpty
    let (next, changed) := (items (msg.get "toolsAdded")).foldl note (seen,removed)
    seen := next
    index := index + 1
    if changed then folded := index
  return folded

def systemPrefix (messages : List Value) (options : Value) : List Value :=
  let mid := (options.get "supportsMidConvoSystemMessages").truth
  let support := piTranscriptSupport mid (options.get "supportsAdditionalTools").truth
    (options.get "supportsToolSearch").truth
  let sys := messages.filter isSystem
  if support = "changes" then []
  else if mid && support == "additions" then
    sys.take (cutoff sys ((messages.head?.map isSystem).getD false))
  else sys

/-- If mid-conversation system messages are disabled, collapseSystemMessages
    constructs a fresh leading message containing exactly the current Map's values.
    Replaying that declaration list preserves their order and definitions. -/
def selected (context options : Value) :=
  replay (systemPrefix (items (context.get "messages")) options)


private theorem insert_absent (table : Table) (k : String) (v : Value)
    (fresh : k ∉ table.map Prod.fst) : Value.setField k v table = table ++ [(k,v)] := by
  induction table with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,w⟩ := p
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    simp [Value.setField,Ne.symm fresh.1,ih fresh.2]

private theorem replay_fresh (acc entries : Table)
    (unique : ((acc ++ entries).map Prod.fst).Nodup)
    (aligned : ∀ p ∈ entries, name p.2 = p.1) :
    (entries.map (fun p => Edit.add p.2)).foldl applyEdit acc = acc ++ entries := by
  induction entries generalizing acc with
  | nil => simp
  | cons p ps ih =>
    have k := aligned p (by simp)
    have fresh : p.1 ∉ acc.map Prod.fst := by
      simp only [List.map_append,List.map_cons,List.nodup_append] at unique
      intro hit
      exact unique.2.2 _ hit _ (by simp) rfl
    simp only [List.map_cons,List.foldl_cons,applyEdit,k,insert_absent _ _ _ fresh]
    rw [ih]
    · simp
    · simpa using unique
    · exact fun q h => aligned q (by simp [h])

private def Canonical (table : Table) :=
  (table.map Prod.fst).Nodup ∧ ∀ p ∈ table, name p.2 = p.1

private theorem canonical_set (table : Table) (tool : Value) (h : Canonical table) :
    Canonical (Value.setField (name tool) tool table) := by
  have keys (xs : Table) : (Value.setField (name tool) tool xs).map Prod.fst =
      (if name tool ∈ xs.map Prod.fst then xs.map Prod.fst else xs.map Prod.fst ++ [name tool]) := by
    induction xs with
    | nil => simp [Value.setField]
    | cons p ps ih =>
      by_cases hit : p.1 = name tool
      · simp [Value.setField,hit]
      · simp only [Value.setField,hit,ite_false,List.map_cons,List.mem_cons,Ne.symm hit,false_or,ih]
        split <;> rfl
  constructor
  · rw [keys]
    split
    · exact h.1
    · rename_i fresh
      apply List.nodup_append.mpr
      refine ⟨h.1,by simp,?_⟩
      intro a ha b hb eq
      have : b = name tool := by simpa using hb
      exact fresh (by simpa only [eq,this] using ha)
  · intro p mem
    induction table with
    | nil =>
      have eq : p = (name tool,tool) := by simpa [Value.setField] using mem
      rw [eq]
    | cons q qs ih =>
      by_cases hit : q.1 = name tool
      · simp only [Value.setField,hit,ite_true,List.mem_cons] at mem
        rcases mem with rfl | rest
        · rfl
        · exact h.2 p (by simp [rest])
      · simp only [Value.setField,hit,ite_false,List.mem_cons] at mem
        rcases mem with rfl | rest
        · exact h.2 p (by simp)
        · exact ih ⟨(List.nodup_cons.mp h.1).2,fun x hx => h.2 x (by simp [hx])⟩ rest

private theorem canonical_replay (table : Table) (ops : List Edit) (h : Canonical table) :
    Canonical (ops.foldl applyEdit table) := by
  induction ops generalizing table with
  | nil => exact h
  | cons op rest ih =>
    apply ih
    cases op with
    | add t => exact canonical_set _ _ h
    | remove k =>
      exact ⟨((List.filter_sublist ..).map Prod.fst).nodup h.1, fun p hp => h.2 p (List.mem_filter.mp hp).1⟩

theorem replay_collapsed_declarations (msgs : List Value) :
    (((replay msgs).map fun p => Edit.add p.2).foldl applyEdit []) = replay msgs := by
  have canonical : Canonical (replay msgs) :=
    canonical_replay [] _ ⟨by simp,by simp⟩
  exact replay_fresh [] _ canonical.1 canonical.2


theorem unique_selected_names (ctx opts : Value) :
    ((selected ctx opts).map Prod.fst).Nodup :=
  (canonical_replay [] _ ⟨by simp,by simp⟩).1

structure RenderOps where
  input : Value → Value → Value → Value → Value

/-- ECMAScript WhiteSpace and LineTerminator characters removed by String.trim. -/
private def trimSpace (c : Char) : Bool :=
  let n := c.toNat
  [9,10,11,12,13,32,160,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000,0xfeff].contains n ||
    (0x2000 ≤ n && n ≤ 0x200a)

def hasGrammarText : Value → Bool
  | .str s => s.toList.any (fun c => !trimSpace c)
  | _ => false

def grammarProperty (schema : Value) : Option String := do
  guard ((schema.get "type").scalarEq (.str "object"))
  let [.str key] := items (schema.get "required") | none
  guard ((((schema.get "properties").get key).get "type").scalarEq (.str "string"))
  return key

/-- Called only for a supported grammar tool. Validation uses trimmed
    emptiness; transmission preserves the complete original definition. -/
def grammar (tool : Value) : Option Value := do
  let variants := (tool.get "constrainedSampling").get "variants"
  let lark := variants.get "openai_lark"
  let regex := variants.get "openai_regex"
  let (formatName,definition_) ← if hasGrammarText lark then some ("lark",lark)
    else if hasGrammarText regex then some ("regex",regex) else none
  let property ← grammarProperty (tool.get "parameters")
  return .obj [("format",.str formatName),("definition",definition_),("inputProperty",.str property)]

theorem valid_lark_takes_priority (tool : Value) (property : String)
    (lark : hasGrammarText (((tool.get "constrainedSampling").get "variants").get "openai_lark") = true)
    (schema : grammarProperty (tool.get "parameters") = some property) :
    grammar tool = some (.obj [("format",.str "lark"),
      ("definition",((tool.get "constrainedSampling").get "variants").get "openai_lark"),
      ("inputProperty",.str property)]) := by simp [grammar,lark,schema]

private def deferField (options : Value) : List (String × Value) :=
  if (options.get "toolSearchResult").truth then [("defer_loading",.bool true)] else []

/-- A failed required schema/grammar conversion prevents a successful prompt.
    Successful strict declarations carry the compiled parameter tree. -/
private def convertFields (options tool : Value) : Option (String × List (String × Value)) := do
  let config := tool.get "constrainedSampling"
  let kind := config.get "type"
  let strictMode := ((options.get "supportsStrictMode").coalesce (.bool true)).truth
  if kind.scalarEq (.str "grammar") && (options.get "supportsOpenAIGrammarTools").truth then
    let grammar ← grammar tool
    return ("custom",[("format",.obj [("type",.str "grammar"),("syntax",grammar.get "format"),
        ("definition",grammar.get "definition")])] ++ deferField options)
  let schema := tool.get "parameters"
  let constrained := kind.scalarEq (.str "json_schema")
  let checked := if constrained && strictMode then PiStrictSchema.compile schema else none
  if constrained && (config.get "strict").scalarEq (.str "require") && checked.isNone then none else
    let defaultStrict := match options.get "strict" with
      | .undef => Value.bool false
      | x => x
    let strict := if checked.isSome then Value.bool true else defaultStrict
    let params ← if strict.scalarEq (.bool true) then checked.orElse (fun _ => PiStrictSchema.compile schema)
      else some schema
    return ("function",[("parameters",params)] ++ deferField options ++ (if strictMode then [("strict",strict)] else []))

def convert (options tool : Value) : Option Value :=
  (convertFields options tool).map fun (kind,fields) =>
    .obj ([("type",.str kind),("name",tool.get "name"),("description",tool.get "description")] ++ fields)

/-- When the fixed Responses adapter supports strict tools, successful
    compilation determines the actual parameters sent in the declaration. -/
theorem strict_parameters (opts tool params : Value)
    (kind : (tool.get "constrainedSampling").get "type" = .str "json_schema")
    (enabled : ((opts.get "supportsStrictMode").coalesce (.bool true)).truth = true)
    (compiled : PiStrictSchema.compile (tool.get "parameters") = some params) :
    (convert opts tool).map (fun wire => wire.get "parameters") = some params ∧
    (convert opts tool).map (fun wire => wire.get "strict") = some (.bool true) := by
  simp only [convert,convertFields,kind,enabled,compiled]
  cases loading : (opts.get "toolSearchResult").truth <;>
    simp [Value.scalarEq,deferField,loading] <;> exact ⟨rfl,rfl⟩

theorem required_invalid_stops_declaration (opts tool : Value)
    (kind : (tool.get "constrainedSampling").get "type" = .str "json_schema")
    (required : (tool.get "constrainedSampling").get "strict" = .str "require")
    (bad : PiStrictSchema.compile (tool.get "parameters") = none) :
    convert opts tool = none := by
  simp only [convert,convertFields,kind,required,bad]
  cases supported : ((opts.get "supportsStrictMode").coalesce (.bool true)).truth <;> rfl

theorem conversion_preserves_name (opts tool result : Value)
    (ok : convert opts tool = some result) : result.get "name" = tool.get "name" := by
  unfold convert at ok
  cases h : convertFields opts tool with
  | none => simp [h] at ok
  | some fields =>
    simp only [h,Option.map_some,Option.some.injEq] at ok
    subst result
    rfl

private theorem converted_names (opts : Value) (table : Table) (out : List Value)
    (ok : table.mapM (fun p => convert opts p.2) = some out) :
    out.map (fun t => t.get "name") = table.map (fun p => p.2.get "name") := by
  induction table generalizing out with
  | nil => cases ok; rfl
  | cons p ps ih =>
    simp only [List.mapM_cons] at ok
    cases first : convert opts p.2 with
    | none => simp [first] at ok
    | some v =>
      cases rest : ps.mapM (fun p => convert opts p.2) with
      | none => simp [first,rest] at ok
      | some vs =>
        simp [first,rest] at ok
        subst out
        simp only [List.map_cons, conversion_preserves_name _ _ _ first, ih _ rest]

def declarations (ctx opts : Value) :=
  (selected ctx opts).mapM fun p => convert (opts.get "toolOptions") p.2

/-- Projection onto the two fields read by buildParams. The undefined sentinel
    represents failure, outside the successful-request wire theorems. -/
def prepare (ops : RenderOps) (model context providers options : Value) : Value :=
  match declarations context options with
  | none => .undef
  | some tools => .obj [("input",ops.input model context providers options),("requestTools",.arr tools)]

theorem selected_history (context options : Value) (key : String) :
    lookup key (selected context options) =
      (((systemPrefix (items (context.get "messages")) options).filter isSystem).flatMap edits).foldl
        (onName key) none := replay_history _ _

theorem same_tool_history (a b : List Value) (opts : Value)
    (systems : a.filter isSystem = b.filter isSystem)
    (leading : (a.head?.map isSystem).getD false = (b.head?.map isSystem).getD false) :
    systemPrefix a opts = systemPrefix b opts := by simp only [systemPrefix,systems,leading]

theorem selected_names_in_order (ctx opts : Value) (out : List Value)
    (ok : declarations ctx opts = some out) :
    out.map (fun t => t.get "name") = (selected ctx opts).map (fun p => p.2.get "name") :=
  converted_names _ _ _ ok

theorem collapsed_uses_all_system_changes (msgs : List Value) (opts : Value)
    (collapsed : (opts.get "supportsMidConvoSystemMessages").truth = false) :
    systemPrefix msgs opts = msgs.filter isSystem := by
  unfold systemPrefix
  simp [collapsed,piTranscriptSupport]
  split <;> simp (config := { decide := true })

theorem inline_changes_have_no_top_level_tools (msgs : List Value) (opts : Value)
    (mid : (opts.get "supportsMidConvoSystemMessages").truth = true)
    (additional : (opts.get "supportsAdditionalTools").truth = true) :
    systemPrefix msgs opts = [] := by simp [systemPrefix,piTranscriptSupport,mid,additional]

theorem top_level_declarations (ops : RenderOps) (model ctx providers opts : Value) (tools : List Value)
    (ok : declarations ctx opts = some tools) :
    (prepare ops model ctx providers opts).get "requestTools" = .arr tools := by
  simp only [prepare,ok]
  rfl

end HarnessSecurity.PiTranscript
