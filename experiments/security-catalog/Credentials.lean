import Proofs

namespace HarnessSecurity.Credentials
open HarnessSecurity Pure

/-- Array.from iterates JS string code points. A lone UTF-16 surrogate can
occur in a JS string and has no Lean Char, so store its numeric value. -/
abbrev Units := List Nat

def providerEnd (s : Units) : Nat :=
  ((s.findIdx? (fun c => c == 45 || c == 95)).map (·+1)).getD 0

inductive Release
  | short (size : Nat)
  | partialKey (publicHead : Units) (hiddenLength : Nat) (publicTail : Units)
  deriving DecidableEq

def release (cs : Units) : Release :=
  let off := providerEnd cs
  if dshPreviewVisible cs.length off then
    .partialKey (cs.take (off+5)) (cs.length-off-9) (cs.drop (cs.length-4))
  else .short cs.length

def Release.render : Release → Units
  | .short n => List.replicate n 0x2022
  | .partialKey head n tail => head ++ List.replicate n 0x2022 ++ tail

def preview (cs : Units) : Units :=
  let off := providerEnd cs
  if dshPreviewVisible cs.length off then
    cs.take (off+5) ++ List.replicate (cs.length-off-9) 0x2022 ++ cs.drop (cs.length-4)
  else List.replicate cs.length 0x2022

theorem preview_factors (s : Units) : preview s = (release s).render := by
  cases h : dshPreviewVisible s.length (providerEnd s) <;> simp [preview,release,h,Release.render]

structure StoreEntry where
  stored : Option Units
  inherited : Option Units
  fallback : Option (String × Units) -- source tag and value

structure Info where
  configured : Bool
  source : Option String
  writable : Bool
  preview : Option Units
  deriving DecidableEq, Repr

def describe (e : StoreEntry) : Info :=
  match e.stored with
  | some s => ⟨true,some "file",true,some (preview s)⟩
  | none =>
    if e.inherited.isSome then ⟨true,some "env",true,none⟩ else
    match e.fallback with
    | some (source,_) => ⟨true,some source,true,none⟩
    | none => ⟨false,none,true,none⟩

/-- Information that a successful default local describe may release. The
fallback or environment value never appears here, even when no file shadows it. -/
def publicInput (e : StoreEntry) : Option Release × Option String :=
  (e.stored.map release,
   if e.stored.isSome then some "file" else if e.inherited.isSome then some "env" else e.fallback.map Prod.fst)

def publicInfo (p : Option Release × Option String) : Info :=
  ⟨p.2.isSome,p.2,true,p.1.map Release.render⟩

theorem local_view_factors (e : StoreEntry) : describe e = publicInfo (publicInput e) := by
  rcases e with ⟨(_|s),(_|i),(_|⟨source,f⟩)⟩ <;>
    simp [describe,publicInfo,publicInput,preview_factors]

/-- The controller lists its successful, validated requests in order, then
Object.fromEntries retains the last occurrence for a repeated reference. The
time-indexed store allows different completions independent of Promise order. -/
def response (refs : List String) (snap : Nat → String → StoreEntry) : List (String × Info) :=
  let pairs := refs.zipIdx.map (fun (key,i) => (key,describe (snap i key)))
  refs.eraseDups.filterMap fun key => (pairs.reverse.lookup key).map (key,·)

theorem describe_noninterference (refs : List String) (l r : Nat → String → StoreEntry)
    (publicMatch : ∀ ki ∈ refs.zipIdx, publicInput (l ki.2 ki.1) = publicInput (r ki.2 ki.1)) :
    response refs l = response refs r := by
  unfold response
  have eqs : refs.zipIdx.map (fun (key,i) => (key,describe (l i key))) =
      refs.zipIdx.map (fun (key,i) => (key,describe (r i key))) := by
    apply List.map_congr_left
    intro ki hk
    simp only [local_view_factors,publicMatch ki hk]
  rw [eqs]

structure Key where
  provider : String
  kind : String
  value : String

/-- Stock persisted/read-only stores emit only provider and kind. Runtime Map
initialization and replacements preserve first insertion order while the last
value wins. Overridden providers report api_key, including an empty override. -/
def piList (store : String → String → String → Array String) (rows overrides : List Key) :=
  let stored := rows.map fun r => (r.provider,store r.provider r.kind r.value)
  let runtime := overrides.map fun r => (r.provider,#[r.provider,"api_key"])
  let entries := stored ++ runtime
  (entries.map Prod.fst).eraseDups.filterMap fun key => entries.reverse.lookup key

theorem pi_complete_list_private (rows overrides : List Key) (replace : Key → String)
    (overlaySecret : Key → String) :
    let changed := rows.map fun r => {r with value := replace r}
    let overlay := overrides.map fun r => {r with value := overlaySecret r}
    piList piStoredInfo rows overrides = piList piStoredInfo changed overlay ∧
    piList piReadOnlyInfo rows overrides = piList piReadOnlyInfo changed overlay := by
  simp [piList,List.map_map,Function.comp_def,piStoredInfo,piReadOnlyInfo]

end HarnessSecurity.Credentials
