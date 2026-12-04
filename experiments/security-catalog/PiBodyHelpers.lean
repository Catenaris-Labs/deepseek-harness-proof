import PiTranscript
import «PiOptionProgram.types»

namespace HarnessSecurity.PiBody
open Pure

def cacheKey : Value → Value
  | .str s => .str (String.ofList (s.toList.take piCacheKeyLimit.toNat))
  | _ => .undef

theorem cache_prefix (s : String) :
    cacheKey (.str s) = .str (String.ofList (s.toList.take 64)) := rfl

theorem cache_suffix_private (a b : String) (h : a.toList.take 64 = b.toList.take 64) :
    cacheKey (.str a) = cacheKey (.str b) := by rw [cache_prefix,cache_prefix,h]

def available (model : Value) : List String :=
  if !(model.get "reasoning").truth then ["off"]
  else piLevels.toList.filter fun level =>
    let mapped := (model.get "thinkingLevelMap").get level
    piLevelAllowed level (mapped.scalarEq .null) (mapped.scalarEq .undef)

def selectLevel (levels allowed : List String) (req : String) : String :=
  let fallback := allowed.head?.getD "off"
  if allowed.contains req then req
  else if levels.contains req then
    let i := levels.idxOf req
    (((levels.drop i).find? allowed.contains).orElse
      (fun _ => (levels.take i).reverse.find? allowed.contains)).getD fallback
  else fallback

def clampLevel (model level : Value) : Value :=
  let req := match level with | .str s => s | _ => ""
  .str (selectLevel piLevels.toList (available model) req)

theorem level_choice_public (a b : Value) (level : Value)
    (reason : a.get "reasoning" = b.get "reasoning")
    (mapping : a.get "thinkingLevelMap" = b.get "thinkingLevelMap") :
    clampLevel a level = clampLevel b level := by simp only [clampLevel,available,reason,mapping]

/-- Selecting the sampling layer examines the presence of a mapping and
    explicit null. Its string contents do not select the layer. -/
theorem layer_uses_availability (a b : Value) (level : Value)
    (reason : (a.get "reasoning").truth = (b.get "reasoning").truth)
    (flags : ∀ s ∈ piLevels.toList,
      let x := (a.get "thinkingLevelMap").get s
      let y := (b.get "thinkingLevelMap").get s
      x.scalarEq .null = y.scalarEq .null ∧ x.scalarEq .undef = y.scalarEq .undef) :
    clampLevel a level = clampLevel b level := by
  have same : available a = available b := by
    unfold available
    rw [reason]
    split
    · rfl
    · apply List.filter_congr
      intro s mem
      simp only [(flags s mem).1,(flags s mem).2]
  simp only [clampLevel,same]

abbrev Entries := List (String × String)

structure Ambient where
  processEnv : Option Entries
  bun : Bool
  cached : Option Entries
  /-- Current observation of readFileSync; none means it threw. -/
  procRead : Option String

def entry (row : String) : Option (String × String) :=
  match row.splitOn "=" with
  | key :: v :: rest => if key.isEmpty then none else some (key,String.intercalate "=" (v::rest))
  | _ => none

def parseProc (raw : String) : Entries :=
  ((raw.splitOn (String.singleton (Char.ofNat 0))).filterMap entry).reverse

theorem proc_last_value (raw key value : String) :
    (parseProc raw).lookup key = some value ↔
    ∃ before after : Entries, (raw.splitOn (String.singleton (Char.ofNat 0))).filterMap entry =
      before ++ (key,value) :: after ∧ ∀ p ∈ after, key != p.1 := by
  rw [List.lookup_eq_some_iff]
  constructor
  · rintro ⟨later,earlier,h,last⟩
    refine ⟨earlier.reverse,later.reverse,?_,?_⟩
    · simpa [parseProc,List.reverse_append,List.append_assoc] using congrArg List.reverse h
    · simpa using last
  · rintro ⟨earlier,later,h,last⟩
    refine ⟨later.reverse,earlier.reverse,?_,?_⟩
    · unfold parseProc
      rw [h]
      simp
    · simpa using last

def lookup (es : Entries) (k : String) := (es.lookup k).getD ""

def firstUse (state : Ambient) : Entries := state.cached.getD ((state.procRead.map parseProc).getD [])

def presentString (s : String) : Option String := if s.isEmpty then none else some s

def preferred (scope : Value) (processValue : String) :=
  let first := match scope with | .str s => presentString s | _ => none
  first.orElse (fun _ => presentString processValue)

/-- Value and new cache after the short-circuit lookup. -/
def envRead (a : Ambient) (key : String) (scope : Value) : Option String × Option Entries :=
  let es := a.processEnv.getD []
  match preferred (scope.get key) (lookup es key) with
  | some s => (some s,a.cached)
  | none =>
    if piSkipProcEnv a.processEnv.isSome a.bun (!es.isEmpty) then (none,a.cached)
    else
      let cache := firstUse a
      (presentString (lookup cache key),some cache)

def envValue (a : Ambient) (key scope : Value) : Value :=
  match key with
  | .str k => ((envRead a k scope).1.map Value.str).getD .undef
  | _ => .undef

theorem scope_priority (a : Ambient) (k s : String) (scope : Value)
    (has : scope.get k = .str s) (nonempty : s.isEmpty = false) :
    envRead a k scope = (some s,a.cached) := by simp [envRead,preferred,presentString,has,nonempty]

theorem cache_reused (c : Entries) (x y : Ambient) (hx : x.cached = some c) (hy : y.cached = some c)
    (process : x.processEnv = y.processEnv) (bun : x.bun = y.bun) (k : String) (scope : Value) :
    envRead x k scope = envRead y k scope := by simp only [envRead,firstUse,hx,hy,process,bun,Option.getD_some]

theorem skip_keeps_cache (a : Ambient) (key : String) (scope : Value)
    (skip : piSkipProcEnv a.processEnv.isSome a.bun (!(a.processEnv.getD []).isEmpty) = true) :
    (envRead a key scope).2 = a.cached := by
  cases e : preferred (scope.get key) (lookup (a.processEnv.getD []) key) <;> simp [envRead,e,skip]

theorem fallback_fills_cache (a : Ambient) (key : String) (scope : Value)
    (miss : preferred (scope.get key) (lookup (a.processEnv.getD []) key) = none)
    (fallback : piSkipProcEnv a.processEnv.isSome a.bun (!(a.processEnv.getD []).isEmpty) = false) :
    envRead a key scope = (presentString (lookup (firstUse a) key),some (firstUse a)) := by
  simp [envRead,miss,fallback]

theorem node_lookup (a : Ambient) (node : a.bun = false) (key : String) (scope : Value) :
    (envRead a key scope).1 = preferred (scope.get key) (lookup (a.processEnv.getD []) key) := by
  cases e : preferred (scope.get key) (lookup (a.processEnv.getD []) key) <;>
    simp [envRead,e,node,piSkipProcEnv]

theorem node_other_names_private (x y : Ambient) (nx : x.bun = false) (ny : y.bun = false)
    (key : String) (left right : Value) (scope : left.get key = right.get key)
    (processValue : lookup (x.processEnv.getD []) key = lookup (y.processEnv.getD []) key) :
    (envRead x key left).1 = (envRead y key right).1 := by
  rw [node_lookup x nx,node_lookup y ny,scope,processValue]

abbrev Prompt := Value → Value → Value → Value → Value

structure PublicOps where
  transcript : PiTranscript.RenderOps
  ambient : Ambient

def PublicOps.prompt (ops : PublicOps) : Prompt := PiTranscript.prepare ops.transcript

end HarnessSecurity.PiBody
